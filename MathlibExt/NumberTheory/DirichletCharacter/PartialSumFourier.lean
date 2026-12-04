/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Fourier transform of Dirichlet character partial sums

For a nontrivial primitive character, the nonzero Fourier coefficients of its partial sums are
given by its inverse character and its Gauss sum.

The proofs are adapted from the Formal-Math repository's formalization of Leo Goldmakher and Youness Lamzouri,
*Large even order character sums*, arXiv:1205.3525v2 (2012).
-/

open Finset MeasureTheory

namespace DirichletCharacter

/-- The sum of `χ(n)` over `1 ≤ n ≤ u.val`, using the least nonnegative representative of `u`
when the modulus is positive. -/
@[expose] public noncomputable def partialSum {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ZMod q) : ℂ :=
  ∑ n ∈ range u.val, χ (n + 1)

/-- The partial sum at zero is empty. -/
@[simp] public theorem partialSum_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : χ.partialSum 0 = 0 := by
  simp [partialSum]

/-- For a nontrivial character, the cyclic backward difference of the partial sums is the
character itself, including at zero. -/
public theorem partialSum_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (u : ZMod q) : χ.partialSum u - χ.partialSum (u - 1) = χ u := by
  have hq1 : q ≠ 1 := fun h => hχ (χ.level_one' h)
  by_cases hu : u = 0
  · subst u
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
    have hsum : (∑ n ∈ range (q + 1), χ (n : ZMod (q + 1))) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        _ = ∑ n : ZMod (q + 1), χ n := by
          apply Fintype.sum_equiv (ZMod.finEquiv (q + 1)).toEquiv
          intro n
          exact congrArg χ (ZMod.natCast_zmod_val (ZMod.finEquiv (q + 1) n))
        _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    rw [sum_range_succ'] at hsum
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, χ.map_zero' hq1, add_zero] at hsum
    simp [partialSum, ZMod.val_neg_one, χ.map_zero' hq1, hsum]
  · have huv : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)
    have hv : (u - 1).val = u.val - 1 := by
      rw [ZMod.val_sub (by rw [ZMod.val_one'' hq1]; exact huv), ZMod.val_one'' hq1]
    have h : u.val - 1 + 1 = u.val := Nat.sub_add_cancel huv
    unfold partialSum
    rw [hv]
    nth_rw 1 [← h]
    rw [sum_range_add_sub_sum_range, sum_range_one, Nat.add_zero, ← Nat.cast_add_one, h,
      ZMod.natCast_zmod_val]

/-- At a nonzero frequency, the DFT of the partial sums of a nontrivial primitive character
is the inverse character at the negative frequency times the Gauss sum, divided by the
Fourier multiplier of the backward difference. -/
public theorem dft_partialSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (k : ZMod q) (hk : k ≠ 0) :
    ZMod.dft (χ.partialSum) k =
      χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar / (1 - ZMod.stdAddChar (-k)) := by
  have he : (1 : ℂ) - ZMod.stdAddChar (-k) ≠ 0 := by
    rw [sub_ne_zero, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one, ZMod.injective_stdAddChar.ne_iff]
    exact (neg_ne_zero.mpr hk).symm
  have hshift : ZMod.dft (fun u => χ.partialSum (u - 1)) k =
      ZMod.stdAddChar (-k) * ZMod.dft (χ.partialSum) k := by
    rw [ZMod.dft_eq_fourier, ZMod.dft_eq_fourier]
    simpa only [Function.comp_def, ZMod.stdAddChar_apply, Circle.smul_def, smul_eq_mul,
      sub_eq_add_neg, neg_mul, one_mul] using
      congrFun (Fourier.fourierIntegral_comp_add_right ZMod.toCircle Measure.count
        χ.partialSum (-1)) k
  have hdiff : (χ : ZMod q → ℂ) = χ.partialSum - (fun u => χ.partialSum (u - 1)) :=
    funext fun u => (χ.partialSum_sub hne u).symm
  have ht := hχ.fourierTransform_eq_inv_mul_gaussSum k
  rw [hdiff, map_sub, Pi.sub_apply, hshift] at ht
  apply (eq_div_iff he).mpr
  calc
    _ = ZMod.dft (χ.partialSum) k - ZMod.stdAddChar (-k) * ZMod.dft (χ.partialSum) k := by
      rw [mul_sub, mul_one, mul_comm (ZMod.dft _ _)]
    _ = _ := ht

end DirichletCharacter
