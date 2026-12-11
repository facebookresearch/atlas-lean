# A `C¹` vector field is Lipschitz-extendable near a point

Let `f : ℝ^ι → ℝ^ι` be `C¹` at
`x⋆` (sup norm on `ℝ^ι`). Then there are `ρ > 0`, `K ≥ 0` and a vector field `g` that is
`K`-Lipschitz on all of `ℝ^ι` and agrees with `f` on the closed ball of radius `ρ` about `x⋆`.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS (2012), Section 2.2 (a `C¹` field is locally Lipschitz); derived here from Mathlib's `ContDiffAt.exists_lipschitzOnWith` and the McShane extension `LipschitzOnWith.extend_pi`.
