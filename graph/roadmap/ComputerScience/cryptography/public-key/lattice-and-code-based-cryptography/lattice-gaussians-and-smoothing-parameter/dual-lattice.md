# Dual lattice

For a `ℤ`-submodule `L` of a real inner-product space `E`, the dual
lattice `L^*` is Mathlib's `LinearMap.BilinForm.dualSubmodule` applied to `innerₗ E`:
vectors `y` with `innerₗ E y x ∈ (1 : Submodule ℤ ℝ)` for all `x ∈ L`. By
real-inner-product symmetry this is `⟪x, y⟫ ∈ ℤ` (as a real number).
