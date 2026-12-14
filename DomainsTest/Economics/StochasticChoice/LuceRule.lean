/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.StochasticChoice.LuceRule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the Luce rule characterization

The Luce rule of positive values is a random choice rule that its values represent. Values that
are proportional represent the same rule, and values that are not do not. The Luce rule of the
positive reals, each valued by itself, is rich, so the hypotheses of the characterization hold
together.
-/

@[expose] public section

open Domains.Economics.StochasticChoice

namespace DomainsTest.Economics.StochasticChoice.LuceRule

variable {S : Type*} [DecidableEq S]

/-- The Luce rule of a value function: options of `B` are chosen from `A` with probability
`v(B ∩ A) / v(A)`. -/
noncomputable def luceRule (v : S → ℝ) : Finset S → Finset S → ℝ :=
  fun B A => (∑ s ∈ B ∩ A, v s) / ∑ s ∈ A, v s

theorem isRandomChoiceRule_luceRule {v : S → ℝ} (hv : ∀ s, 0 < v s) :
    IsRandomChoiceRule (luceRule v) where
  nonneg B A _ :=
    div_nonneg (Finset.sum_nonneg fun s _ => (hv s).le) (Finset.sum_nonneg fun s _ => (hv s).le)
  le_one B A hA :=
    div_le_one_of_le₀
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun s _ _ => (hv s).le)
      (Finset.sum_nonneg fun s _ => (hv s).le)
  add B C A _ hBC := by
    have hd : Disjoint (B ∩ A) (C ∩ A) :=
      hBC.mono Finset.inter_subset_left Finset.inter_subset_left
    simp only [luceRule]
    rw [Finset.union_inter_distrib_right, Finset.sum_union hd, add_div]
  self A hA := by
    simp only [luceRule, Finset.inter_self]
    exact div_self (Finset.sum_pos (fun s _ => hv s) hA).ne'

theorem luceRepresents_luceRule (v : S → ℝ) : LuceRepresents v (luceRule v) := by
  intro A s hs
  simp only [luceRule, Finset.singleton_inter_of_mem hs, Finset.sum_singleton]

/-! ### Uniqueness of values up to scale -/

/-- Doubling every value gives the same Luce rule. -/
example : LuceRepresents (fun _ : Fin 3 => (2 : ℝ)) (luceRule fun _ => 1) :=
  (satisfiesIndependence_iff_isLuceRule.2 _ _ _ (fun _ => one_pos) (fun _ => two_pos)
    (luceRepresents_luceRule _)).2 ⟨2, two_pos, fun _ => by norm_num⟩

/-- Values that are not proportional to the constant ones do not represent the uniform rule. -/
example : ¬ LuceRepresents (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
    (luceRule fun _ => 1) := by
  intro h
  obtain ⟨α, -, hw⟩ := (satisfiesIndependence_iff_isLuceRule.2 _ _ _ (fun _ => one_pos)
    (fun i => by split_ifs <;> norm_num) (luceRepresents_luceRule _)).1 h
  have h0 := hw 0
  have h1 := hw 1
  norm_num at h0 h1
  linarith

/-! ### A rich Luce rule -/

/-- The options are the positive reals, each valued by itself. -/
abbrev Pos : Type := {x : ℝ // 0 < x}

/-- Every positive total is the value of a two-element set of positive reals that avoids any
given finite set. -/
theorem exists_pair_sum (F : Finset Pos) {t : ℝ} (ht : 0 < t) :
    ∃ B : Finset Pos, Disjoint B F ∧ ∑ s ∈ B, s.1 = t := by
  obtain ⟨b, ⟨hb0, hbt⟩, hbF⟩ := (Set.Ioo_infinite (half_pos ht)).exists_notMem_finset
    (F.image Subtype.val ∪ F.image fun s => t - s.1)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hbF
  have hb : 0 < t - b := by linarith
  refine ⟨{⟨b, hb0⟩, ⟨t - b, hb⟩}, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro s hs hsF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hbF.1 _ hsF rfl
    · exact hbF.2 _ hsF (by simp)
  · rw [Finset.sum_pair (by intro h; have := congrArg Subtype.val h; dsimp at this; linarith)]
    change b + (t - b) = t
    ring

theorem isRich_luceRule : IsRich (luceRule fun s : Pos => s.1) := by
  intro A C hA δ hδ0 hδ1
  have ha : 0 < ∑ s ∈ A, s.1 := Finset.sum_pos (fun s _ => s.2) hA
  obtain ⟨B, hBF, hB⟩ := exists_pair_sum (C ∪ A)
    (t := (∑ s ∈ A, s.1) * (1 - δ) / δ) (div_pos (mul_pos ha (by linarith)) hδ0)
  refine ⟨B, (Finset.disjoint_union_right.1 hBF).1, ?_⟩
  have hBA : Disjoint A B := (Finset.disjoint_union_right.1 hBF).2.symm
  simp only [luceRule, Finset.inter_eq_left.2 Finset.subset_union_left, Finset.sum_union hBA, hB]
  field_simp
  ring

/-- The hypotheses of the characterization hold together: the rich Luce rule of the positive
reals satisfies independence. -/
example : SatisfiesIndependence (luceRule fun s : Pos => s.1) :=
  (satisfiesIndependence_iff_isLuceRule.1 _ (isRandomChoiceRule_luceRule fun s => s.2)
    isRich_luceRule).2 ⟨_, fun s => s.2, luceRepresents_luceRule _⟩

end DomainsTest.Economics.StochasticChoice.LuceRule
