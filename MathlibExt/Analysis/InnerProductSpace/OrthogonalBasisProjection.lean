/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Orthogonal projection in a basis of arbitrary lengths

The coordinates of the projection in an orthogonal basis are obtained by pairing with each
basis vector and dividing by its squared norm.
-/

@[expose] public section

namespace Module.Basis

/-- **Projection formula in an orthogonal basis.** Let $(b_i)$ be a finite orthogonal basis
of a subspace $U$ of a real or complex inner product space. For any ambient vector $x$, its
orthogonal projection onto $U$ is $\sum_i (\langle b_i,x\rangle/\|b_i\|^2)b_i$, using the
inner product linear in the second argument. The $b_i$ need not be unit vectors.
The hypothesis `U.HasOrthogonalProjection` holds for such $U$:
`Module.Basis.finiteDimensional_of_finite` makes $U$ finite-dimensional,
`FiniteDimensional.completeSpace` makes it complete, and
`Submodule.HasOrthogonalProjection.ofCompleteSpace` then applies.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024), §6C, 6.57(i), p. 215
(https://linear.axler.net/LADR4e.pdf#page=229), gives the projection formula for an orthonormal
basis of a finite-dimensional subspace. The version for a non-normalized orthogonal basis,
with squared norms in the denominators, is derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 5, §3. -/
theorem orthogonalProjectionOnto_eq_sum_of_pairwise_orthogonal {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (b : Basis ι 𝕜 U)
    (hb : Pairwise fun i j ↦ inner 𝕜 (b i) (b j) = 0) (x : E) :
    U.orthogonalProjectionOnto x = ∑ i, (inner 𝕜 (b i : E) x / (‖b i‖ : 𝕜) ^ 2) • b i := by
  classical
  let p := U.orthogonalProjectionOnto x
  calc
    p = ∑ i, b.repr p i • b i := (b.sum_repr p).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hi : (‖b i‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (b.ne_zero i)
      apply (eq_div_iff (pow_ne_zero 2 hi)).mpr
      calc
        _ = inner 𝕜 (b i) (∑ j, b.repr p j • b j) := by
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
          · intro j _ hji
            rw [inner_smul_right, hb hji.symm, mul_zero]
          · simp
        _ = _ := by
          rw [b.sum_repr]
          exact U.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x

end Module.Basis
