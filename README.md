# Single-Probe Marginal Blindness and Multi-Axis Le Cam Chi-Square Minimax Sample-Complexity Bound (`ActionSufficiency.OP4`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25647894.svg)](https://doi.org/10.5281/zenodo.25647894)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization closing Problem `OP-4` (§7.6 Finale `6/6`) of *Action Sufficiency, Resource Economy, and Distributed Intelligence* ([`doi:10.5281/zenodo.25601139`](https://doi.org/10.5281/zenodo.25601139)).

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`ActionSufficiency.OP4.single_probe_marginal_blindness`** — Projecting out the second coordinate of every pair collapses `pairProb δ j` identically onto the uniform `(1/2)^D` law for every hidden axis `j ∈ Fin D` and correlation `δ`.
2. **`ActionSufficiency.OP4.lecam_minimax_multiple_axis_sample_bound`** — For `D ≥ 1`, `|δ| ≤ 1`, and any randomized decision rule `ψ : Dataset m D → ℝ` (`0 ≤ ψ ≤ 1`) with false-alarm rate `≤ α` under `nullDatasetProb` and worst-case missed-detection rate `≤ β` across `j ∈ Fin D` (`α + β ≤ 1`), `(D : ℝ) * (1 - α - β) ^ 2 ≤ (1 + δ ^ 2) ^ m - 1`.
