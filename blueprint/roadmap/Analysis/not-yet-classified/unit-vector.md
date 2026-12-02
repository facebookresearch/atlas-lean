# Coordinate criterion for the complex Euclidean unit sphere

For a finite index type I and x : EuclideanSpace ℂ I, the canonical Hermitian ℓ² norm
calculates the sphere condition as

x∈Metric.sphere(0)1 ⇔ ∑i star(xᵢ) * xᵢ = 1 in ℂ.

The empty-index case is included: the sum is zero and the unit sphere is empty.

This calculation uses `mem_sphere_zero_iff_norm` and the
[Euclidean norm formula][norm-formula], which expresses the norm as
√(∑i ‖xᵢ‖²). For a complex coordinate z, star(z) * z is the complex image of ‖z‖².

[norm-formula]:
https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L160
