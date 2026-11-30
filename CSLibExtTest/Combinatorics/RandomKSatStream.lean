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

example : blockKillProbability (n := 0) (k := 0) ∅ 0 = 1 := by
  simp [blockKillProbability_zero]

example : blockKillProbability (k := 0) noVars 0 = 0 := by
  simp [blockKillProbability_zero, noVars]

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
example (B : ℝ) : clippedFirstFailureVariance 0 0 B = 0 := by
  have hzero : clippedFirstFailure (n := 0) (k := 0) B = fun _ => 0 := by
    funext ω
    have hcap : ⌊B * ((0 : ℕ) : ℝ)⌋₊ = 0 := by simp
    rw [clippedFirstFailure_of_cap_le B (by rw [hcap]; exact zero_le), hcap]
    simp
  simp [clippedFirstFailureVariance_eq, hzero, ProbabilityTheory.evariance]

end Cslib.Combinatorics.RandomKSat
