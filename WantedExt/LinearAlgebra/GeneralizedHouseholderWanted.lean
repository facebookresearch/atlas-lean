/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.GeneralizedHouseholder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectrum, determinant and norm of a generalized Householder matrix

## References

* [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
  (§4.2–4.3, p. 6 and Appendix C.2, p. 23)][grazzi2025statetracking].
-/

@[expose] public section

namespace Matrix

open Polynomial Submodule WithLp
open scoped Matrix.Norms.L2Operator

/-- **Spectrum, determinant and norm of a generalized Householder matrix.** Let `H = I - βkkᵀ`
over `ℝ`, where `k ≠ 0`, and let `τ = β (kᵀk)`. Then `Hk = (1 − τ)k`, the orthogonal complement
of `k` is fixed, and `det H = 1 − τ`. The characteristic polynomial is
`(X − 1)^(d − 1) (X − (1 − τ))` in dimension `d`. For `d ≥ 2` its real spectrum is
`{1, 1 − τ}`. For `β ≠ 0` the eigenspaces at `1` and `1 − τ` are respectively the orthogonal
complement and the span of `k`; for `β = 0`, `H = I`.

For all `x`, the squared Euclidean norm changes by subtracting
`β (2 − τ) (kᵀx)²`; the induced Euclidean operator norm is at most one exactly for `τ ∈ [0, 2]`.
At `τ = 1` the operator is orthogonal projection onto the complement and at `τ = 2` it is
reflection across it. For a unit normal, `τ = β`.

Source: [Grazzi et al., *Unlocking state-tracking in linear RNNs through negative eigenvalues*
(§4.2–4.3, Eqs. (2)–(3), Prop. 1(1), p. 6; App. C.2, p. 23)][grazzi2025statetracking].
The paper uses unit normals and gives the square expansion on a unit
input; it does not state the determinant, the characteristic polynomial, or the single-factor
norm converse. -/
theorem_wanted generalizedHouseholder_spectrum_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (k : ι → ℝ) (hk : k ≠ 0) :
    let H := generalizedHouseholder β k
    let τ := β * (k ⬝ᵥ k)
    let K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ toLp 2 k)ᗮ
    H *ᵥ k = (1 - τ) • k ∧
    (∀ x ∈ K, H.toEuclideanLin x = x) ∧
    H.det = 1 - τ ∧
    H.charpoly = (X - C 1) ^ (Fintype.card ι - 1) * (X - C (1 - τ)) ∧
    (2 ≤ Fintype.card ι → spectrum ℝ H = {1, 1 - τ}) ∧
    (β ≠ 0 → Module.End.eigenspace H.toEuclideanLin 1 = K ∧
      Module.End.eigenspace H.toEuclideanLin (1 - τ) = ℝ ∙ toLp 2 k) ∧
    (β = 0 → H = 1) ∧
    (∀ x : ι → ℝ, ‖toLp 2 (H *ᵥ x)‖ ^ 2 =
      ‖toLp 2 x‖ ^ 2 - β * (2 - τ) * (k ⬝ᵥ x) ^ 2) ∧
    (‖H‖ ≤ 1 ↔ τ ∈ Set.Icc 0 2) ∧
    (τ = 1 → H.toEuclideanLin = K.starProjection.toLinearMap) ∧
    (τ = 2 → H.toEuclideanLin = K.reflection.toLinearEquiv.toLinearMap)

end Matrix
