# Weak Laplacian in `L²`

`L` is the weak Laplacian of `u` on `Ω` when `u, L ∈ L²(Ω)` and
`∫_Ω u Δψ = ∫_Ω L ψ` for every `ψ ∈ C_c^∞(Ω)`, where `Δ` is Mathlib's Laplacian
(`InnerProductSpace.instLaplacian`). Unlike `CylinderSobolev.IsWeakLaplacianOn`, it applies
Mathlib's `Δ` to the test function and asks for `L²` membership rather than local
integrability.

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, UC Davis, Chapter 3, Definition 3.1 (summed over the multi-indices `2 eᵢ`).
