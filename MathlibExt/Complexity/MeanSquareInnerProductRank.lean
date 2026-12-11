/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open BooleanCube
open scoped RealInnerProductSpace

/-- **Exact mean-square error of linear compression of a parity table.**
On the uniform $n$-bit sign cube take the rows indexed by all parities. Fix any real linear
space $V$ of row functions and let $k$ be its dimension. Replacing each parity by its
best row in $V$ gives mean squared error exactly $1-k/2^n$, averaging uniformly over both
row indices and inputs. Every choice of replacement rows in $V$ incurs at least this error.
In particular, changing the orientation of a fixed-dimensional space cannot improve the
mean-square cost for this signed inner-product communication table.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Theorem 2.11 and inner-product example, pp. 35–37;
Lemma 5.5, pp. 66–67.
The draft treats the exact rank and discrepancy; this is a mean-square approximation formula. -/
theorem mean_square_inner_product_rank (n : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (BoolCube n))) :
    let loss := fun g : Finset (Fin n) → V => 𝔼 S, 𝔼 x, (cubeChi n S x-(g S).val x)^2
    ∃ best, loss best = 1-(Module.finrank ℝ V:ℝ)/2^n ∧ ∀ g, loss best ≤ loss g := by
  classical
  intro loss
  let H (S : Finset (Fin n)) : EuclideanSpace ℝ (BoolCube n) := WithLp.toLp 2 (cubeChi n S)
  let N : ℝ := 2^n
  have Np : N ≠ 0 := pow_ne_zero _ (by norm_num)
  have ch S : ‖H S‖^2=N := by
    rw [EuclideanSpace.real_norm_sq_eq]; change ∑ x : BoolCube n, cubeChi n S x^2 = _
    simp [sq,cubeChi_mul_self,N,BoolCube]
  have orth (z : EuclideanSpace ℝ (BoolCube n)) : (∑ S, ⟪z,H S⟫^2) = N*‖z‖^2 := by
    have coef S : ⟪z,H S⟫=N*boolFourierCoeff n (fun x => z x) S := by
      rw [PiLp.inner_apply,boolFourierCoeff_eq_sum_div_two_pow]; dsimp [H,N]
      rw [mul_div_cancel₀ _ (by positivity)]; apply sum_congr rfl; intro x _; simp [mul_comm]
    simp_rw [coef,mul_pow, ← mul_sum, ← expect_sq_eq_sum_boolFourierCoeff_sq,
      expect_eq_sum_div_two_pow]
    rw [EuclideanSpace.real_norm_sq_eq]; dsimp [N]; field_simp
  let b := stdOrthonormalBasis ℝ V
  let best S := V.orthogonalProjectionOnto (H S)
  have projected : (∑ S, ‖best S‖^2) = N*Module.finrank ℝ V := by
    simp_rw [← b.sum_sq_inner_right]; dsimp only [best]
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [sum_comm]; simp_rw [orth]
    have unit j : ‖(b j).val‖=1 := b.orthonormal.norm_eq_one j
    simp [unit,mul_comm]
  have distance g : loss g = (∑ S, ‖H S-(g S).val‖^2)/N^2 := by
    dsimp only [loss]
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_finset,Fintype.card_fin,
      card_boolCube,Nat.cast_pow,Nat.cast_ofNat, ← Finset.sum_div,EuclideanSpace.real_norm_sq_eq]
    change ((∑ S, ∑ x,(cubeChi n S x-(g S).val x)^2)/N)/N = _; field_simp; rfl
  have split S : ‖H S-(best S).val‖^2 = N-‖best S‖^2 := by
    have z := V.starProjection_inner_eq_zero (H S) (best S).val (best S).property
    change ⟪H S-(best S).val,(best S).val⟫=0 at z
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at z
    rw [norm_sub_sq_real,ch]; change _ = N-‖(best S).val‖^2; linarith
  refine ⟨best,?_,?_⟩
  · rw [distance]; simp_rw [split,sum_sub_distrib,projected]
    simp only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat]; dsimp [N]; field_simp
  · intro g; rw [distance,distance]; apply div_le_div_of_nonneg_right _ (sq_nonneg N)
    apply sum_le_sum; intro S _; apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    change ‖H S-V.starProjection (H S)‖ ≤ _; rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (g S)

end MathlibExt.Computability.CommunicationComplexity
