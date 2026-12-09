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

private lemma count_congr {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) : count G = count H := by
  unfold count
  apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr e.toEquiv) ?_)
  intro S
  rw [Equiv.finsetCongr_apply]
  have h (x : G) :
      coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : H)) (e x) =
        coverCount (fun y : S => (y : G)) x := by
    rw [← coverCount_reindex (S.equivMap e.toEquiv.toEmbedding)]
    unfold coverCount
    congr 1
    apply Finset.filter_congr
    intro I _
    change (∑ i ∈ I, e (i : G)) = e x ↔ (∑ i ∈ I, (i : G)) = x
    rw [← map_sum, e.injective.eq_iff]
  change (∀ x, coverCount (fun y : S => (y : G)) x = 1) ↔
    ∀ x, coverCount (fun y : S.map e.toEquiv.toEmbedding => (y : H)) x = 1
  constructor
  · intro hS x; obtain ⟨y, rfl⟩ := e.surjective x; exact (h y).trans (hS y)
  · intro hS x; exact (h x).symm.trans (hS (e x))

private def zmodOneProdEquiv (G : Type*) [AddCommGroup G] : ZMod (2 ^ 0) × G ≃+ G where
  toFun := Prod.snd
  invFun y := (0, y)
  left_inv := fun ⟨x, _⟩ => Prod.ext (by
    have hx : x.val < 1 := by simpa using x.val_lt
    have hx0 : x.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private def prodZmodOneEquiv (G : Type*) [AddCommGroup G] : G × ZMod (2 ^ 0) ≃+ G where
  toFun := Prod.fst
  invFun x := (x, 0)
  left_inv := fun ⟨_, y⟩ => Prod.ext rfl (by
    have hy : y.val < 1 := by simpa using y.val_lt
    have hy0 : y.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val y, hy0, Nat.cast_zero])
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Focused test of `count_zmod_two_pow_prod_recurrence`: specializing `.1` at `m = n = 1`
recovers `C(ℤ₂ × ℤ₂) = 3`, and `.2` at `n = 0` gives a degree-0 polynomial evaluating to `1`. -/
example : (count (ZMod (2 ^ 1) × ZMod (2 ^ 1)) : ℤ) = 3 := by
  have hrec := count_zmod_two_pow_prod_recurrence.1 1 1 (by decide) (by decide)
  have h01 : count (ZMod (2 ^ 0) × ZMod (2 ^ 1)) = 1 := by
    rw [count_congr (zmodOneProdEquiv _), count_zmod_two_pow]; decide
  have h10 : count (ZMod (2 ^ 1) × ZMod (2 ^ 0)) = 1 := by
    rw [count_congr (prodZmodOneEquiv _), count_zmod_two_pow]; decide
  have h00 : count (ZMod (2 ^ 0) × ZMod (2 ^ 0)) = 1 := by
    rw [count_congr (zmodOneProdEquiv _), count_zmod_two_pow]; decide
  rw [show (1 - 1 : ℕ) = 0 from rfl] at hrec
  rw [h01, h10, h00] at hrec
  norm_num at hrec
  exact hrec

example : ∃ p : Polynomial ℚ, p.natDegree = 0 ∧ p.eval 0 = 1 ∧
    ∀ m : ℕ, (count (ZMod (2 ^ m) × ZMod (2 ^ 0)) : ℚ) =
      2 ^ (m * (m - 1) / 2) * p.eval (m : ℚ) := by
  obtain ⟨p, hdeg, hev⟩ := count_zmod_two_pow_prod_recurrence.2 0
  have h00 : count (ZMod (2 ^ 0) × ZMod (2 ^ 0)) = 1 := by
    rw [count_congr (zmodOneProdEquiv _), count_zmod_two_pow]; decide
  have hp0 : p.eval 0 = 1 := by
    have h0 := hev 0 (Nat.zero_le 0)
    rw [h00] at h0
    norm_num at h0
    exact h0.symm
  exact ⟨p, hdeg, hp0, fun m => by simpa using hev m (Nat.zero_le m)⟩

/-- Negative boundary test: the `ZMod 4` formula fails at `n = 0` (`C(ℤ₁ × ℤ₄) = 2 ≠ 1`). -/
example : (count (ZMod (2 ^ 0) × ZMod 4) : ℚ) ≠
    (2 : ℚ) ^ (2 * (0 : ℤ) - 2) * 2 ^ (0 * (0 - 1) / 2) * ((0 : ℚ) ^ 2 + 11 * 0 + 4) := by
  have h0 : count (ZMod (2 ^ 0) × ZMod 4) = 2 := by
    rw [count_congr (zmodOneProdEquiv (ZMod 4))]
    have h4 : count (ZMod 4) = count (ZMod (2 ^ 2)) := rfl
    rw [h4, count_zmod_two_pow]
    decide
  rw [h0]
  norm_num

end MathlibExtTest.Combinatorics.Additive.PerfectSubsetSumCoverComplete
