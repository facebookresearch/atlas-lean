/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Uniqueness in finite-dimensional least squares

For a fixed right-hand side, the normal equation has a unique solution exactly when its
coefficient matrix is invertible. The residual is measured in the Euclidean norm, for both
real and complex matrices.

## Main results

- `Matrix.existsUnique_leastSquares_iff_isUnit_gram`: the Gram matrix detects uniqueness of the
  least-squares minimizer, with no consistency or rank assumption.
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Uniqueness of least squares.** For a real or complex rectangular matrix $A$ and a given
right-hand side $b$, there is exactly one vector $x$ minimizing the Euclidean norm of $b-Ax$
if and only if $A^*A$ is invertible.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed.,
[§6C, 6.61, p. 217](https://linear.axler.net/LADR4e.pdf#page=231), identifies the unique nearest
point in a finite-dimensional subspace;
[6.70(a), p. 222](https://linear.axler.net/LADR4e.pdf#page=236) describes the minimizing inputs
as a translate of the kernel. For $\ker(T^*T)=\ker T$ on nonzero
finite-dimensional spaces, see [§7E, 7.64(b), p. 270](https://linear.axler.net/LADR4e.pdf#page=284).
The Gram-invertibility criterion for uniqueness of the coefficient vector is proved here for
arbitrary finite row and column labels, including empty ones.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 5, §4.1.2.
-/
theorem existsUnique_leastSquares_iff_isUnit_gram (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    (∃! x : EuclideanSpace 𝕜 n, ∀ z, ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin z‖) ↔
      IsUnit (Aᴴ * A) := by
  classical
  let T := A.toEuclideanLin
  let G := (Aᴴ * A).toEuclideanLin
  have normal (x : EuclideanSpace 𝕜 n) :
      (∀ z, ‖b - T x‖ ≤ ‖b - T z‖) ↔ G x = T.adjoint b := by
    have h := T.toContinuousLinearMap.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero b x
    rw [map_sub, sub_eq_zero, eq_comm] at h
    change (∀ z, ‖b - T x‖ ≤ ‖b - T z‖) ↔ T.adjoint (T x) = T.adjoint b at h
    simpa only [G, toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint]
      using h
  have gram : IsUnit (Aᴴ * A) ↔ G.ker = ⊥ :=
    (isUnit_map_iff (toLpLinAlgEquiv 2) (Aᴴ * A)).symm.trans (LinearMap.isUnit_iff_ker_eq_bot G)
  rw [gram]
  constructor
  · rintro ⟨x, hx, huniq⟩
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    have h : x + v = x := huniq _ ((normal _).mpr (by
      rw [map_add, LinearMap.mem_ker.mp hv, add_zero]
      exact (normal x).mp hx))
    simpa using h
  · intro hG
    have hinj := LinearMap.ker_eq_bot.mp hG
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (T.adjoint b)
    exact ⟨x, (normal x).mpr hx, fun z hz ↦ hinj (((normal z).mp hz).trans hx.symm)⟩

end Matrix
