/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.SocialChoiceMonotonicity

open MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity

-- The domain has three reports. Each report values its own outcome at 1,
-- the preceding outcome at 2, and the following outcome at 0.
private def reportFn (t a : Fin 3) : ℝ :=
  if a = t then 1
  else if (t = 0 ∧ a = 2) ∨ (t = 1 ∧ a = 0) ∨ (t = 2 ∧ a = 1) then 2 else 0

private def domain (_ : Unit) : Set (Fin 3 → ℝ) := Set.range reportFn

private def report (t : Fin 3) : domain () := ⟨reportFn t, ⟨t, rfl⟩⟩

private theorem reportFn_injective : Function.Injective reportFn := by
  intro a b h
  by_contra hab
  have hd := congrFun h a
  have ha : reportFn a a = 1 := by simp [reportFn]
  rw [ha, reportFn, ite_eq_right hab] at hd
  split at hd <;> norm_num at hd

private noncomputable def ownOutcome (v : ∀ i : Unit, domain i) : Fin 3 :=
  Classical.choose (v ()).property

private theorem ownOutcome_report (t : Fin 3) : ownOutcome (fun _ ↦ report t) = t :=
  reportFn_injective (Classical.choose_spec (report t).property)

private theorem unit_update (v : ∀ i : Unit, domain i) (r : domain ()) :
    Function.update v () r = fun _ ↦ r := by
  funext i
  cases i
  simp

-- Every two-report comparison holds with equality.
example : IsWeaklyMonotone ownOutcome := by
  intro i v r
  cases i
  obtain ⟨a, ha⟩ := (v ()).property
  obtain ⟨b, hb⟩ := r.property
  have hv : v = fun _ ↦ report a := by
    funext i
    cases i
    exact Subtype.ext ha.symm
  have hr : r = report b := Subtype.ext hb.symm
  subst v r
  rw [unit_update, ownOutcome_report, ownOutcome_report]
  change reportFn a b - reportFn a a ≤ reportFn b b - reportFn b a
  fin_cases a <;> fin_cases b <;> norm_num [reportFn]

-- The cycle 0 → 1 → 2 → 0 instead has three strictly negative gains.
example : ¬ IsCyclicallyMonotone ownOutcome := by
  intro h
  let c : Fin 4 → Fin 3 := ![0, 1, 2, 0]
  have hcycle := h () (fun _ ↦ report 0) 3 (fun j ↦ report (c j)) (by rfl)
  simp only [unit_update, ownOutcome_report, Fin.sum_univ_three] at hcycle
  change (0 : ℝ) ≤ (reportFn 1 1 - reportFn 1 0) + (reportFn 2 2 - reportFn 2 1) +
    (reportFn 0 0 - reportFn 0 2) at hcycle
  norm_num [reportFn] at hcycle

-- Returning the following outcome instead gives a negative two-report comparison.
private noncomputable def followingOutcome (v : ∀ i : Unit, domain i) : Fin 3 :=
  if ownOutcome v = 0 then 1 else if ownOutcome v = 1 then 2 else 0

example : ¬ IsWeaklyMonotone followingOutcome := by
  intro h
  have hw := h () (fun _ ↦ report 0) (report 1)
  rw [unit_update] at hw
  simp only [followingOutcome, ownOutcome_report] at hw
  norm_num [report, reportFn] at hw

private def preceding (t : Fin 3) : Fin 3 := if t = 0 then 2 else if t = 1 then 0 else 1

private noncomputable def preferredOutcome (v : ∀ i : Unit, domain i) : Fin 3 :=
  preceding (ownOutcome v)

private theorem preferred_ge (r : domain ()) (a : Fin 3) :
    r.val a ≤ r.val (preferredOutcome (fun _ ↦ r)) := by
  obtain ⟨t, ht⟩ := r.property
  have hr : r = report t := Subtype.ext ht.symm
  subst r
  rw [preferredOutcome, ownOutcome_report]
  change reportFn t a ≤ reportFn t (preceding t)
  fin_cases t <;> fin_cases a <;> norm_num [preceding, reportFn]

-- Choosing the report's best outcome is cyclically monotone even when outcomes vary.
example : IsCyclicallyMonotone preferredOutcome := by
  intro i v n c hc
  cases i
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [unit_update, unit_update, sub_nonneg]
    exact preferred_ge _ _

-- If the choice never changes, every step has zero gain, including repeated endpoints.
example : IsCyclicallyMonotone (V := domain) (fun _ ↦ (0 : Fin 3)) := by
  intro i v n c hc
  simp

-- When reports differ only by constants, gains telescope on closed cycles. Individual gains
-- may be negative, so cyclic monotonicity does not require each step to be nonnegative.
private def sameDifferences (_ : Unit) : Set (Bool → ℝ) := {v | v true = v false + 1}

private def outcomeIndex (a : Bool) : ℝ := if a then 1 else 0

private theorem gain_eq (r : sameDifferences ()) (a b : Bool) :
    r.val b - r.val a = outcomeIndex b - outcomeIndex a := by
  have h : r.val true = r.val false + 1 := r.property
  cases a <;> cases b <;> simp [outcomeIndex] <;> linarith only [h]

example (f : (∀ i : Unit, sameDifferences i) → Bool) : IsCyclicallyMonotone f := by
  intro i v n c hc
  cases i
  simp_rw [gain_eq]
  let g (j : Fin (n + 1)) := outcomeIndex (f (Function.update v () (c j)))
  change 0 ≤ ∑ j : Fin n, (g j.succ - g j.castSucc)
  rw [Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ g
  have hp := Fin.sum_univ_castSucc g
  have he : g (Fin.last n) = g 0 := by simp [g, hc]
  linarith only [hs, hp, he]

-- Agent `false` cannot change the outcome by changing its own report. Agent `true`
-- always gets an outcome maximizing its reported valuation.
private def unrestricted (_ : Bool) : Set (Bool → ℝ) := Set.univ

private noncomputable def bestOutcome (u : Bool → ℝ) : Bool :=
  if u false ≤ u true then true else false

private theorem le_bestOutcome (u : Bool → ℝ) (a : Bool) : u a ≤ u (bestOutcome u) := by
  by_cases h : u false ≤ u true
  · rw [show bestOutcome u = true by simp [bestOutcome, h]]
    cases a
    · exact h
    · exact le_rfl
  · rw [show bestOutcome u = false by simp [bestOutcome, h]]
    cases a
    · exact le_rfl
    · exact (not_le.mp h).le

private noncomputable def followSecond (v : ∀ i : Bool, unrestricted i) : Bool :=
  bestOutcome (v true).val

example : IsWeaklyMonotone followSecond := by
  intro i v r
  cases i with
  | false => simp [followSecond]
  | true =>
    simp only [followSecond, Function.update_self]
    have h₁ := le_bestOutcome (v true).val (bestOutcome r.val)
    have h₂ := le_bestOutcome r.val (bestOutcome (v true).val)
    linarith only [h₁, h₂]

example : IsCyclicallyMonotone followSecond := by
  intro i v n c hc
  refine Finset.sum_nonneg fun k _ ↦ ?_
  cases i with
  | false => simp [followSecond]
  | true =>
    simp only [followSecond, Function.update_self, sub_nonneg]
    exact le_bestOutcome _ _

end MathlibExtTest.GameTheory.MechanismDesign.SocialChoiceMonotonicity
