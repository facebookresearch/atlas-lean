/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.PermutationTower
import Mathlib.Tactic

noncomputable section

open OrbitTower Set Function Topology
open scoped unitInterval

namespace PermutationTowerTest

local notation "T" => UnitAddCircle

-- A single infinite permutation has both a two-cycle and an infinite orbit. Only the
-- selected orbit determines the answer, even though both composites have the same lower map.
private abbrev mixed : Equiv.Perm (Bool ⊕ ℤ) := (Equiv.swap true false).sumCongr shift
private lemma left_pow (k : ℤ) (b : Bool) : ∃ c : Bool, (mixed ^ k) (.inl b) = .inl c := by
  induction k using Int.induction_on generalizing b with
  | zero => exact ⟨b, rfl⟩
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply]; exact ih (Equiv.swap true false b)
  | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply]; exact ih ((Equiv.swap true false).symm b)
private lemma right_pow (k z : ℤ) : (mixed ^ k) (.inr z) = .inr (z + k) := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]; change (mixed ^ _) (.inr (z + 1)) = _
    rw [ih]; congr 1; omega
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]; change (mixed ^ _) (.inr (z - 1)) = _
    rw [ih]; congr 1; omega

example : IsCoveringMap (tower mixed (.inl true)) ∧ ¬ IsCoveringMap (tower mixed (.inr 17)) := by
  constructor
  · apply (covering_iff ..).mpr
    apply (Set.finite_range (Sum.inl : Bool → Bool ⊕ ℤ)).subset
    rintro _ ⟨k, rfl⟩; obtain ⟨c, hc⟩ := left_pow k true; exact ⟨c, hc.symm⟩
  · intro h; have hf := (covering_iff ..).mp h
    apply (Set.infinite_range_of_injective (f := fun k : ℤ ↦ (mixed ^ k) (.inr 17)) ?_) hf
    intro a b eq
    change (mixed ^ a) (.inr 17) = (mixed ^ b) (.inr 17) at eq
    rw [right_pow, right_pow, Sum.inr.injEq] at eq; exact add_left_cancel eq

-- The time -3 sheet of the bilateral shift sees the index -1 when coordinate 2 doubles.
-- Over the same base loop the initial sheet at time 0 instead lifts a full, closed circle.
private def oneAt (n : ℤ) (a : T) (i : ℤ) : T := if i = n then a else 0
private def line (k n : ℤ) (d : ℝ) : C(I, Level ℤ) := by
  refine ⟨fun t ↦ ((k : ℝ), oneAt n (↑((t : ℝ) / d))), continuous_const.prodMk
    (continuous_pi fun i ↦ ?_)⟩
  by_cases e : i = n <;> simp [oneAt, e] <;> fun_prop
private def circuit : C(I, Base shift) := by
  let := action shift
  exact ⟨down shift ∘ line 0 (-1) 1, (integer_cover shift).continuous.comp (line ..).continuous⟩
private lemma project_far : tower shift 2 ∘ line (-3) 2 2 = circuit := by
  funext t; change down shift (up 2 (line (-3) 2 2 t)) = down shift (line 0 (-1) 1 t)
  apply (down_eq ..).mpr; refine ⟨-3, ?_⟩; apply Prod.ext
  · change ((-3 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) = ((-3 : ℤ) : ℝ); simp
  · funext i; by_cases e : i = 2
    · subst i; rw [up_at]; change oneAt (-1) (↑((t : ℝ) / 1)) ((shift ^ (-3 : ℤ)) 2) =
        2 • oneAt 2 (↑((t : ℝ) / 2)) 2
      rw [show (shift ^ (-3 : ℤ)) 2 = -1 by decide]; simp only [oneAt, ite_true, div_one]
      rw [← AddCircle.coe_nsmul]; congr 1; simp [nsmul_eq_mul]; ring
    · rw [up_off _ _ e]; change oneAt (-1) (↑((t : ℝ) / 1)) ((shift ^ (-3 : ℤ)) i) =
        oneAt 2 (↑((t : ℝ) / 2)) i
      have h : (shift ^ (-3 : ℤ)) i ≠ -1 := by
        rw [← show (shift ^ (-3 : ℤ)) 2 = -1 by decide]; exact (shift ^ (-3 : ℤ)).injective.ne e
      simp only [oneAt, h, e, ite_false]
private lemma project_near : tower shift 2 ∘ line 0 (-1) 1 = circuit := by
  funext t; apply congrArg (down shift); apply Prod.ext
  · rfl
  · funext i; by_cases h : i = 2
    · subst i; rw [up_at]
      change 2 • oneAt (-1) (↑((t : ℝ) / 1)) 2 = oneAt (-1) (↑((t : ℝ) / 1)) 2
      simp [oneAt]
    · exact up_off _ _ h
private lemma unique_at (k n : ℤ) (d : ℝ) (h : tower shift 2 ∘ line k n d = circuit)
    (l : C(I, Level ℤ)) (hl : tower shift 2 ∘ l = circuit) (hz : l 0 = line k n d 0) :
    l = line k n d := by
  have hx := uniqueLift shift 2 circuit (line k n d 0) (congrFun h 0).symm
  exact hx.unique ⟨hl, hz⟩ ⟨h, rfl⟩
example (l : C(I, Level ℤ)) (hl : tower shift 2 ∘ l = circuit) (hz : l 0 = line (-3) 2 2 0) :
    (l 1).2 2 = (↑(1 / 2 : ℝ) : T) ∧ l 1 ≠ l 0 := by
  rw [unique_at _ _ _ project_far l hl hz]
  constructor
  · change oneAt 2 (↑((1 : ℝ) / 2)) 2 = _; simp [oneAt]
  · intro e
    have hh := congrArg (fun v : Level ℤ ↦ v.2 2) e
    change oneAt 2 (↑((1 : ℝ) / 2)) 2 = oneAt 2 (↑((0 : ℝ) / 2)) 2 at hh
    simp only [oneAt, ite_true, zero_div, AddCircle.coe_zero] at hh
    have hm : (1 / 2 : ℝ) ∈ Ico 0 1 := by constructor <;> norm_num
    exact (by norm_num : (1 / 2 : ℝ) ≠ 0) ((AddCircle.coe_eq_zero_iff_of_mem_Ico hm).mp hh)
example (l : C(I, Level ℤ)) (hl : tower shift 2 ∘ l = circuit) (hz : l 0 = line 0 (-1) 1 0) :
    l 1 = l 0 := by
  rw [unique_at _ _ _ project_near l hl hz]; apply Prod.ext
  · rfl
  · funext i; by_cases e : i = -1 <;> simp [line, oneAt, e, AddCircle.coe_period]
example : PathConnectedSpace (Level ℤ) ∧ PathConnectedSpace (Base shift) ∧
    ¬ IsCoveringMap (tower shift 2) := ⟨inferInstance, inferInstance, shift_not_covering _⟩

end PermutationTowerTest
