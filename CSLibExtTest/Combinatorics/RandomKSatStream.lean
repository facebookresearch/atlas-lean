/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.RandomKSatStream
import Mathlib.Tactic.NormNum

/-! Regressions for the common assignment requirement, clipping, and survival values. -/

namespace Cslib.Combinatorics.RandomKSat

open scoped ENat

private def support : {s : Finset (Fin 1) // s.card = 1} :=
  ⟨Finset.univ, by simp⟩

private def oneClause (b : Bool) : ProperClause 1 1 :=
  (clauseEquiv 1 1).symm ⟨support, fun _ => b⟩

private theorem oneClause_sat_iff (a : Fin 1 → Bool) (b : Bool) :
    ClauseSat a (oneClause b) ↔ a 0 = b := by
  rw [clauseSat_iff_exists_sign, oneClause, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨i, hi⟩
    have hv : i.val = (0 : Fin 1) := Subsingleton.elim _ _
    simpa only [hv] using hi
  · intro he
    exact ⟨⟨0, Finset.mem_univ _⟩, he⟩

private def mixed : ℕ → ProperClause 1 1 :=
  fun j => if j = 0 then oneClause false else oneClause true

private def same : ℕ → ProperClause 1 1 :=
  fun _ => oneClause true

private theorem mixed_survives_short {g : ℕ} (hg : g ≤ 1) :
    PrefixSurvives Finset.univ mixed g := by
  rw [prefixSurvives_iff]
  refine ⟨fun _ => false, Finset.mem_univ _, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  simp [mixed, oneClause_sat_iff]

example : PrefixSurvives Finset.univ mixed 1 := mixed_survives_short le_rfl

-- The second clause also survives on its own, with the opposite assignment.
example : PrefixSurvives Finset.univ (fun j => mixed (j + 1)) 1 := by
  rw [prefixSurvives_iff]
  refine ⟨fun _ => true, Finset.mem_univ _, ?_⟩
  intro j _
  simp [mixed, oneClause_sat_iff]

private theorem mixed_fails_two : ¬ PrefixSurvives Finset.univ mixed 2 := by
  rw [prefixSurvives_iff]
  rintro ⟨a, _, ha⟩
  have hf : a 0 = false := by simpa [mixed, oneClause_sat_iff] using ha 0 (by decide)
  have ht : a 0 = true := by simpa [mixed, oneClause_sat_iff] using ha 1 (by decide)
  simp [hf] at ht

private theorem mixed_failure : firstFailure mixed = 2 := by
  apply le_antisymm
  · exact (le_firstFailure_iff mixed _).mp le_rfl 2 mixed_fails_two
  · apply (le_firstFailure_iff mixed _).mpr
    intro g hg
    have h : 2 ≤ g := by
      by_contra hn
      exact hg (mixed_survives_short (by omega))
    exact_mod_cast h

private theorem same_failure : firstFailure same = ⊤ := by
  refine le_antisymm le_top ((le_firstFailure_iff same _).mpr ?_)
  intro g hg
  exfalso
  apply hg
  rw [prefixSurvives_iff]
  exact ⟨fun _ => true, Finset.mem_univ _, fun _ _ => (oneClause_sat_iff _ _).mpr rfl⟩

private theorem oneVarCap (b : ℕ) : ⌊(b : ℝ) * ((1 : ℕ) : ℝ)⌋₊ = b := by
  rw [Nat.cast_one, mul_one, Nat.floor_natCast]

example : clippedFirstFailure (1 : ℝ) mixed = 1 := by
  have h := clippedFirstFailure_of_cap_le ((1 : ℕ) : ℝ) (ω := mixed) (by
    rw [oneVarCap, mixed_failure]
    exact_mod_cast (show (1 : ℕ) ≤ 2 from by decide))
  rw [oneVarCap] at h
  simpa only [Nat.cast_one] using h

example : unboundedFirstFailure same = 0 := unboundedFirstFailure_of_top same_failure

example : unboundedFirstFailure mixed = 2 :=
  unboundedFirstFailure_of_nat (m := 2) mixed_failure

-- A cutoff above the finite failure time leaves that time unchanged.
example : clippedFirstFailure (3 : ℝ) mixed = 2 := by
  have h := clippedFirstFailure_of_failure_le ((3 : ℕ) : ℝ) (ω := mixed) (by
    rw [oneVarCap, mixed_failure]
    exact_mod_cast (show (2 : ℕ) ≤ 3 from by decide))
  simpa only [Nat.cast_ofNat] using h.trans (unboundedFirstFailure_of_nat (m := 2) mixed_failure)

-- This would be zero if the implementation projected to `ℕ` before clipping.
example : clippedFirstFailure (2 : ℝ) same = 2 := by
  have h := clippedFirstFailure_of_cap_le ((2 : ℕ) : ℝ) (ω := same) (by
    rw [same_failure]
    exact le_top)
  rw [oneVarCap] at h
  simpa only [Nat.cast_ofNat] using h

private def noVars : Finset (Fin 0 → Bool) := {fun i => Fin.elim0 i}

local instance : Nonempty (ProperClause 0 0) :=
  ⟨(clauseEquiv 0 0).symm ⟨⟨∅, by simp⟩, fun i => Fin.elim0 i.val⟩⟩

example : blockKillProbability (n := 0) 0 ∅ 0 = 1 := by
  simp [blockKillProbability_zero]

example : blockKillProbability 0 noVars 0 = 0 := by
  simp [blockKillProbability_zero, noVars]

open MeasureTheory in
private theorem streamLaw_noClauses : streamLaw 0 1 = 0 := by
  have huniv : (Set.univ : Set (ProperClause 0 1)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro c _
    have hc := c.property
    simp at hc
  have h : ¬ ∀ _ : ℕ, IsProbabilityMeasure (clauseLaw 0 1) := by
    intro hprob
    have hm : clauseLaw 0 1 Set.univ = 1 := (hprob 0).measure_univ
    rw [huniv, measure_empty] at hm
    exact zero_ne_one hm
  rw [streamLaw_eq_infinitePi, Measure.infinitePi, dite_eq_right h]

-- In contrast to the nonempty clause space, even the empty set starts with zero kill mass.
example : blockKillProbability (n := 0) 1 ∅ 0 = 0 := by
  simp [blockKillProbability_eq_mass, streamLaw_noClauses]

example (B : ℝ) : ProbabilityTheory.variance (clippedFirstFailure B) (streamLaw 0 1) = 0 := by
  rw [streamLaw_noClauses, ProbabilityTheory.variance_zero_measure]

example : survivalValue (n := 0) 0 0 ∅ = 0 := by
  simp [survivalValue_zero]

example : survivalValue 0 0 noVars = 1 := by
  simp [survivalValue_zero, noVars]

-- An empty clause, the only possible clause with no variables, has no satisfying coordinate.
example : survivalValue 0 1 noVars = 0 := by
  apply survivalValue_one_eq_zero_of
  intro c a _ hac
  obtain ⟨i, _⟩ := (clauseSat_iff_exists_sign a c).mp hac
  exact i.val.elim0

open MeasureTheory in
private noncomputable def oneClauseEquiv : Bool ≃ ProperClause 1 1 :=
  Equiv.ofBijective oneClause <| by
    constructor
    · intro b c hbc
      have hs := (oneClause_sat_iff (fun _ => b) b).mpr rfl
      rw [hbc] at hs
      exact (oneClause_sat_iff _ c).mp hs
    · intro c
      rcases he : clauseEquiv 1 1 c with ⟨s, q⟩
      have hs : s = support := by
        apply Subtype.ext
        exact Finset.eq_univ_of_card s.val (by simpa using s.property)
      subst s
      refine ⟨q ⟨0, Finset.mem_univ _⟩, ?_⟩
      apply (clauseEquiv 1 1).injective
      rw [oneClause, Equiv.apply_symm_apply, he]
      congr
      funext i
      exact congrArg q (Subsingleton.elim _ _)

open MeasureTheory in
-- The two possible signs give two clauses and hence mass one half for a singleton.
example : clauseLaw 1 1 {oneClause false} = 1 / 2 := by
  have hcard : Nat.card (ProperClause 1 1) = 2 :=
    (Nat.card_congr oneClauseEquiv).symm.trans (by simp)
  simp only [clauseLaw_apply, hcard, Measure.count_singleton, Nat.cast_ofNat]

section

open MeasureTheory
open scoped ENNReal

local instance : Nonempty (ProperClause 1 1) := ⟨oneClause false⟩

private def oneAssignment (b : Bool) : Fin 1 → Bool := fun _ => b

private theorem oneClause_injective : Function.Injective oneClause := oneClauseEquiv.injective

private theorem oneVar_filter_univ (b : Bool) :
    ((Finset.univ : Finset (Fin 1 → Bool)).filter fun a => ClauseSat a (oneClause b)) =
      {oneAssignment b} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, oneClause_sat_iff,
    Finset.mem_singleton]
  constructor
  · intro ha
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact ha
  · intro ha
    exact congrFun ha 0

-- Each clause keeps exactly one of the two initial assignments.
example (c : ProperClause 1 1) :
    ((Finset.univ : Finset (Fin 1 → Bool)).filter fun a => ClauseSat a c).card = 1 := by
  obtain ⟨b, hb⟩ := oneClauseEquiv.surjective c
  change oneClause b = c at hb
  rw [← hb, oneVar_filter_univ, Finset.card_singleton]

-- Equal signs share a witness; opposite signs kill the prefix, in either order.
private theorem prefixSurvives_two_iff (ω : ℕ → ProperClause 1 1) (b c : Bool)
    (h₀ : ω 0 = oneClause b) (h₁ : ω 1 = oneClause c) :
    PrefixSurvives Finset.univ ω 2 ↔ b = c := by
  rw [prefixSurvives_iff]
  constructor
  · rintro ⟨a, _, ha⟩
    have hb : a 0 = b := by simpa only [h₀, oneClause_sat_iff] using ha 0 (by decide)
    have hc : a 0 = c := by simpa only [h₁, oneClause_sat_iff] using ha 1 (by decide)
    exact hb.symm.trans hc
  · intro h
    subst c
    refine ⟨oneAssignment b, Finset.mem_univ _, ?_⟩
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simpa only [h₀] using (oneClause_sat_iff (oneAssignment b) b).mpr rfl
    · simpa only [h₁] using (oneClause_sat_iff (oneAssignment b) b).mpr rfl

private def twoClauseCylinder (b c : Bool) : Set (ℕ → ProperClause 1 1) :=
  Set.pi (↑({0, 1} : Finset ℕ) : Set ℕ) fun j => {oneClause (if j = 0 then b else c)}

private theorem mem_twoClauseCylinder_iff (ω : ℕ → ProperClause 1 1) (b c : Bool) :
    ω ∈ twoClauseCylinder b c ↔ ω 0 = oneClause b ∧ ω 1 = oneClause c := by
  rw [twoClauseCylinder, Set.mem_pi]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩
  · rintro ⟨h₀, h₁⟩ j hj
    have hj' : j = 0 ∨ j = 1 := by simpa using hj
    rcases hj' with rfl | rfl
    · simpa using h₀
    · simpa using h₁

private theorem killEvent_eq_twoClauseCylinders :
    {ω : ℕ → ProperClause 1 1 | ¬ PrefixSurvives Finset.univ ω 2} =
      twoClauseCylinder false true ∪ twoClauseCylinder true false := by
  ext ω
  change (¬ PrefixSurvives Finset.univ ω 2) ↔ _
  simp only [Set.mem_union, mem_twoClauseCylinder_iff]
  obtain ⟨b, hb⟩ := oneClauseEquiv.surjective (ω 0)
  obtain ⟨c, hc⟩ := oneClauseEquiv.surjective (ω 1)
  change oneClause b = ω 0 at hb
  change oneClause c = ω 1 at hc
  rw [prefixSurvives_two_iff ω b c hb.symm hc.symm, ← hb, ← hc]
  simp only [oneClause_injective.eq_iff]
  cases b <;> cases c <;> decide

private theorem mixedCylinders_disjoint :
    Disjoint (twoClauseCylinder false true) (twoClauseCylinder true false) := by
  refine Set.disjoint_left.mpr ?_
  intro ω hft htf
  have hf := ((mem_twoClauseCylinder_iff ω false true).mp hft).1
  have ht := ((mem_twoClauseCylinder_iff ω true false).mp htf).1
  have h : false = true := oneClause_injective (hf.symm.trans ht)
  cases h

private theorem measurableSet_twoClauseCylinder (b c : Bool) :
    MeasurableSet (twoClauseCylinder b c) := by
  unfold twoClauseCylinder
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

private theorem oneClauseLaw_singleton (b : Bool) : clauseLaw 1 1 {oneClause b} = 1 / 2 := by
  have hcard : Nat.card (ProperClause 1 1) = 2 :=
    (Nat.card_congr oneClauseEquiv).symm.trans (by simp)
  simp only [clauseLaw_apply, hcard, Measure.count_singleton, Nat.cast_ofNat]

private theorem twoClauseCylinder_mass (b c : Bool) :
    streamLaw 1 1 (twoClauseCylinder b c) = (1 / 2) * (1 / 2) := by
  rw [twoClauseCylinder, streamLaw_eq_infinitePi, Measure.infinitePi_pi]
  · rw [Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.prod_singleton]
    simp only [oneClauseLaw_singleton]
  · exact fun _ _ => measurableSet_singleton _

-- The two disjoint mixed-sign cylinders each have product mass (1/2) * (1/2).
example : blockKillProbability (n := 1) 1 Finset.univ 2 = 1 / 2 := by
  have hft := measure_ne_top (streamLaw 1 1) (twoClauseCylinder false true)
  have htf := measure_ne_top (streamLaw 1 1) (twoClauseCylinder true false)
  rw [blockKillProbability_eq_mass, killEvent_eq_twoClauseCylinders,
    measure_union mixedCylinders_disjoint (measurableSet_twoClauseCylinder true false),
    ENNReal.toReal_add hft htf, twoClauseCylinder_mass, twoClauseCylinder_mass]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

private theorem univ_oneClauses :
    (Finset.univ : Finset (ProperClause 1 1)) = {oneClause false, oneClause true} := by
  ext c
  obtain ⟨b, hb⟩ := oneClauseEquiv.surjective c
  change oneClause b = c at hb
  subst c
  cases b <;> simp

private theorem oneVar_clauseStep (f : Finset (Fin 1 → Bool) → ℝ) (S : Finset (Fin 1 → Bool)) :
    clauseStep 1 f S =
      (f (S.filter fun a => ClauseSat a (oneClause false)) +
        f (S.filter fun a => ClauseSat a (oneClause true))) / 2 := by
  have hne : oneClause false ∉ ({oneClause true} : Finset (ProperClause 1 1)) := by
    simp only [Finset.mem_singleton, oneClause_injective.eq_iff]
    decide
  have hcard : Fintype.card (ProperClause 1 1) = 2 :=
    (Fintype.card_congr oneClauseEquiv).symm.trans (by decide)
  rw [clauseStep_eq_sum, hcard, univ_oneClauses, Finset.sum_insert hne, Finset.sum_singleton]
  norm_num

private theorem oneVar_filter_singleton (b c : Bool) :
    (({oneAssignment b} : Finset (Fin 1 → Bool)).filter fun a => ClauseSat a (oneClause c)) =
      if b = c then {oneAssignment b} else ∅ := by
  ext a
  by_cases h : b = c
  · simp only [ite_eq_left h, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨And.left, ?_⟩
    rintro rfl
    exact ⟨rfl, (oneClause_sat_iff _ _).mpr h⟩
  · simp only [ite_eq_right h, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, ha⟩
      exact (h ((oneClause_sat_iff _ _).mp ha)).elim
    · simp

private theorem oneVar_survival_singleton (b : Bool) :
    survivalValue 1 1 {oneAssignment b} = 1 / 2 := by
  rw [survivalValue_succ 1 0, oneVar_clauseStep]
  cases b <;> norm_num [oneVar_filter_singleton, survivalValue_zero]

-- Independently average the second-step survival values over the two first-step singletons.
example : survivalValue (n := 1) 1 2 Finset.univ = 1 / 2 := by
  rw [survivalValue_succ 1 1, oneVar_clauseStep]
  norm_num [oneVar_filter_univ, oneVar_survival_singleton]

end

private theorem empty_survival (m : ℕ) : survivalValue (n := 0) 0 m ∅ = 0 := by
  induction m with
  | zero => simp [survivalValue_zero]
  | succ m ih => simp [survivalValue_succ, clauseStep_eq_sum, ih]

-- The unique assignment survives time zero and is eliminated by the empty clause.
example : lifetime 0 noVars = 1 := by
  have hfilter (c : ProperClause 0 0) : (noVars.filter fun a => ClauseSat a c) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨i, _⟩ := (clauseSat_iff_exists_sign a c).mp (Finset.mem_filter.mp ha).2
    exact i.val.elim0
  have hpositive (m : ℕ) (hm : m ≠ 0) : survivalValue 0 m noVars = 0 := by
    cases m with
    | zero => exact (hm rfl).elim
    | succ m => simp [survivalValue_succ, clauseStep_eq_sum, hfilter, empty_survival]
  rw [lifetime_eq_tsum, tsum_eq_single 0 hpositive]
  simp [survivalValue_zero, noVars]

-- A zero variable count gives cutoff zero for every B, so the statistic is constant.
example (B : ℝ) : ProbabilityTheory.variance (clippedFirstFailure B) (streamLaw 0 0) = 0 := by
  have hzero : clippedFirstFailure (n := 0) (k := 0) B = fun _ => 0 := by
    funext ω
    have hcap : ⌊B * ((0 : ℕ) : ℝ)⌋₊ = 0 := by simp
    rw [clippedFirstFailure_of_cap_le B (by rw [hcap]; exact zero_le), hcap]
    simp
  rw [hzero]
  exact ProbabilityTheory.variance_zero (streamLaw 0 0)

end Cslib.Combinatorics.RandomKSat
