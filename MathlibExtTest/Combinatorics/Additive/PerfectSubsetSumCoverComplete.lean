/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.PerfectSubsetSumCoverComplete

namespace MathlibExtTest.Combinatorics.Additive.PerfectSubsetSumCoverComplete

open MetaMathlibExt PerfectSubsetSumCover

/-- Concrete values of `count (ZMod (2 ^ n) × ZMod 2)` and `count (ZMod (2 ^ n) × ZMod 4)`. -/
example : (count (ZMod (2 ^ 2) × ZMod 2) : ℚ) = 16 := by
  have h := count_zmod_two_pow_prod_small_special.1 2
  norm_num at h
  exact h

example : (count (ZMod (2 ^ 2) × ZMod 4) : ℚ) = 240 := by
  have h := count_zmod_two_pow_prod_small_special.2.1 2 (by decide)
  norm_num at h
  exact h

example : (count (ZMod (2 ^ 2) × ZMod 8) : ℚ) = 5888 := by
  have h := count_zmod_two_pow_prod_small_special.2.2 2 (by decide)
  norm_num at h
  exact h

/-- Concrete values of `count ((Fin 2 → ZMod 2) × ZMod (2 ^ n))` and `Fin 3`. -/
example : (count ((Fin 2 → ZMod 2) × ZMod (2 ^ 1)) : ℚ) = 28 := by
  have h := count_elementary_two_three_prod_zmod.1 1
  norm_num at h
  exact h

example : (count ((Fin 3 → ZMod 2) × ZMod (2 ^ 1)) : ℚ) = 840 := by
  have h := count_elementary_two_three_prod_zmod.2 1
  norm_num at h
  exact h

/-- Elementary abelian cover count at `m = 3`: `count (Fin 3 → ZMod 2) = 28`. -/
example : count (Fin 3 → ZMod 2) = 28 := by
  have h := count_elementary_prod_zmod_two_pow.1 3
  norm_num [Finset.prod_range_succ, Nat.factorial] at h
  omega

/-- Negative boundary test: the `ZMod 4` formula fails at `n = 0` (`C(ℤ₁ × ℤ₄) = 2 ≠ 1`). -/
example : (count (ZMod (2 ^ 0) × ZMod 4) : ℚ) ≠
    2 ^ (2 * 0 - 2) * 2 ^ (0 * (0 - 1) / 2) * ((0 : ℚ) ^ 2 + 11 * 0 + 4) := by
  have h0 : count (ZMod (2 ^ 0) × ZMod 4) = 2 := by
    have e : ZMod (2 ^ 0) × ZMod 4 ≃+ ZMod (2 ^ 2) :=
      { toFun := Prod.snd
        invFun := fun y => (0, y)
        left_inv := fun ⟨x, y⟩ => Prod.ext (by
          have hx : x.val < 1 := by simpa using x.val_lt
          have hx0 : x.val = 0 := by omega
          rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    have hcard : count (ZMod (2 ^ 0) × ZMod 4) = count (ZMod (2 ^ 2)) := by
      unfold count
      apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr e.toEquiv) ?_)
      intro S
      rw [Equiv.finsetCongr_apply]
      have h (x : ZMod (2 ^ 0) × ZMod 4) :
          coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : ZMod (2 ^ 2))) (e x) =
            coverCount (fun y : S => (y : ZMod (2 ^ 0) × ZMod 4)) x := by
        rw [← coverCount_reindex (S.equivMap e.toEquiv.toEmbedding)]
        unfold coverCount
        congr 1
        apply Finset.filter_congr
        intro I _
        change (∑ i ∈ I, e (i : ZMod (2 ^ 0) × ZMod 4)) = e x ↔
          (∑ i ∈ I, (i : ZMod (2 ^ 0) × ZMod 4)) = x
        rw [← map_sum, e.injective.eq_iff]
      change (∀ x, coverCount (fun y : S => (y : ZMod (2 ^ 0) × ZMod 4)) x = 1) ↔
        ∀ x, coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : ZMod (2 ^ 2))) x = 1
      constructor
      · intro hS x; obtain ⟨y, rfl⟩ := e.surjective x; exact (h y).trans (hS y)
      · intro hS x; exact (h x).symm.trans (hS (e x))
    rw [hcard, count_zmod_two_pow]
    decide
  rw [h0]
  norm_num

end MathlibExtTest.Combinatorics.Additive.PerfectSubsetSumCoverComplete
