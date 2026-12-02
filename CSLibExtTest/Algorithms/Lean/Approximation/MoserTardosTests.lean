/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.MoserTardos
import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
import Mathlib.Probability.Independence.InfinitePi

/-! # Regression tests for the Moser–Tardos variable model -/

namespace Cslib.Algorithms.Lean.MoserTardos

open MeasureTheory ProbabilityTheory

private abbrev Values (_ : Bool) := Bool

-- Events 0 and 1 test the left variable, and event 2 tests the right variable.
private def model : VariableModel Bool (Fin 3) Values where
  vbl e := {e == 2}
  bad e := {a | a ⟨e == 2, by simp⟩ = true}
  measurableSet_bad _ := (measurableSet_singleton true).preimage (measurable_pi_apply _)

private theorem holds_iff_event_bit (σ : Bool → Bool) (e : Fin 3) :
    model.Holds σ e ↔ σ (e == 2) = true :=
  model.holds_iff_mem_bad_of_agrees e (a := fun v ↦ σ v) (fun _ ↦ rfl)

private def pick (rightFirst : Bool) : Bool → Bool → Option (Fin 3)
  | true, true => some (if rightFirst then 2 else 0)
  | true, false => some 0
  | false, true => some 2
  | false, false => none

-- A different seed or a change to the next (not current) left entry can change the first pick.
private def rule : SelectionRule model Bool where
  choose seed T k _ := pick (seed != T (false, k false + 1)) (T (false, k false)) (T (true, k true))
  valid seed T k _ := by
    have h (e : Fin 3) : model.Holds (fun v ↦ T (v, k v)) e ↔ T (e == 2, k (e == 2)) = true :=
      holds_iff_event_bit _ e
    cases hL : T (false, k false) <;> cases hR : T (true, k true) <;>
      cases hNext : (seed != T (false, k false + 1)) <;> simp_all +decide [pick]
    all_goals
      intro e
      cases he : (e == 2) <;> simp_all

private def T : ResamplingTable Values := fun c ↦ c.2 == 0

private def T' : ResamplingTable Values := fun c ↦ c.2 == 0 || (!c.1 && c.2 == 1)

-- Read both zero-indexed entries first. Only the selected variable advances in the first step.
example : (model.run rule false T 0).log = [] ∧
    (model.run rule false T 0).count false = 0 ∧ (model.run rule false T 0).count true = 0 :=
  ⟨rfl, rfl, rfl⟩

example : (model.run rule false T 1).count false = 1 ∧
    (model.run rule false T 1).count true = 0 := ⟨rfl, rfl⟩

example : model.Holds (fun v ↦ T (v, (model.run rule false T 0).count v)) 0 :=
  (holds_iff_event_bit _ _).mpr rfl

example : ¬model.Holds (fun v ↦ T (v, (model.run rule false T 1).count v)) 0 := by
  rw [holds_iff_event_bit]
  change ¬(false = true)
  decide

example : (model.run rule false T 4).log = [0, 2] := rfl

example : model.run rule false T 2 = model.run rule false T 4 := rfl

-- The public log distinguishes a resampling from an index past the end of the run.
example : model.executionLog rule false T 0 = some 0 ∧
    model.executionLog rule false T 1 = some 2 ∧ model.executionLog rule false T 2 = none :=
  ⟨rfl, rfl, rfl⟩

example : (model.run rule false (fun _ ↦ false) 3).log = [] := rfl

example : T (false, 0) = T' (false, 0) ∧ T (true, 0) = T' (true, 0) ∧
    model.executionLog rule false T' 0 = some 2 ∧ model.executionLog rule true T 0 = some 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

example : model.dependencyGraph.Adj 0 1 := by
  change (0 : Fin 3) ≠ 1 ∧ ¬Disjoint ({false} : Finset Bool) {false}
  decide

example : ¬model.dependencyGraph.Adj 0 2 ∧ ¬model.dependencyGraph.Adj 0 0 := by
  constructor
  · change ¬((0 : Fin 3) ≠ 2 ∧ ¬Disjoint ({false} : Finset Bool) {true})
    decide
  · exact model.dependencyGraph.loopless.irrefl _

-- The single event is always bad and resamples the two outer variables.
private def twoVariableModel : VariableModel (Fin 3) Unit (fun _ ↦ ℕ) where
  vbl _ := {0, 2}
  bad _ := Set.univ
  measurableSet_bad _ := MeasurableSet.univ

private def twoVariableRule : SelectionRule twoVariableModel Unit where
  choose _ _ _ _ := some ()
  valid _ T k _ :=
    (twoVariableModel.holds_iff_mem_bad_of_agrees ()
      (a := fun v ↦ T (v, k v)) (fun _ ↦ rfl)).mpr (Set.mem_univ _)

-- Distinct rows and columns let the test detect both a missed and a spurious update.
private def numberedTable : ResamplingTable (fun _ : Fin 3 ↦ ℕ) :=
  fun (v, k) ↦ 10 * v.val + k

private def twoVariablePrefix (n : ℕ) : RunPrefix (Fin 3) Unit :=
  twoVariableModel.run twoVariableRule () numberedTable n

#guard List.ofFn (twoVariablePrefix 0).count == [0, 0, 0]
#guard List.ofFn (twoVariablePrefix 1).count == [1, 0, 1]
#guard (List.ofFn fun v ↦ numberedTable (v, (twoVariablePrefix 0).count v)) == [0, 10, 20]
#guard (List.ofFn fun v ↦ numberedTable (v, (twoVariablePrefix 1).count v)) == [1, 10, 21]
#guard (twoVariablePrefix 0).log == []
#guard (twoVariablePrefix 1).log == [()]

-- A perpetually true event on an empty variable set logs a resampling but changes no count.
private def loopingModel : VariableModel Bool Unit Values where
  vbl _ := ∅
  bad _ := Set.univ
  measurableSet_bad _ := MeasurableSet.univ

private def loopingRule : SelectionRule loopingModel Unit where
  choose _ _ _ _ := some ()
  valid _ T k _ :=
    (loopingModel.holds_iff_mem_bad_of_agrees ()
      (a := fun v ↦ T (v, k v)) (fun _ ↦ rfl)).mpr (Set.mem_univ _)

example : (loopingModel.run loopingRule () T 4).count false = 0 ∧
    (loopingModel.run loopingRule () T 4).count true = 0 ∧
    loopingModel.executionLog loopingRule () T 3 = some () := ⟨rfl, rfl, rfl⟩

-- Distinct variable laws must remain distinct even at noninitial columns.
private noncomputable def μ (v : Bool) : Measure (Values v) := Measure.dirac v

private instance (v : Bool) : IsProbabilityMeasure (μ v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.dirac v))

example : (resamplingTableMeasure μ).map (fun t ↦ t (false, 0)) = Measure.dirac false ∧
    (resamplingTableMeasure μ).map (fun t ↦ t (true, 2)) = Measure.dirac true :=
  ⟨Measure.infinitePi_map_eval _ _, Measure.infinitePi_map_eval _ _⟩

example : iIndepFun (fun (c : Bool × ℕ) (t : ResamplingTable Values) ↦ t c)
    (resamplingTableMeasure μ) :=
  iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)

-- A finite-model client can pass this graph and these events to the existing local lemma.
open scoped Classical in
example : (1 : ℝ) ≤ ∑ _ : Unit, if ∀ e, ¬model.Holds (fun _ ↦ false) e then 1 else 0 := by
  have good (e : Fin 3) : ¬model.Holds (fun _ ↦ false) e := by
    rw [holds_iff_event_bit]
    decide
  let A (e : Fin 3) : Set Unit := {a : Unit | model.Holds (fun _ ↦ false) e}
  have hA (e : Fin 3) : A e = ∅ := by
    ext a
    simp [A, good]
  have h :=
    MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneralWanted.lovasz_local_lemma_general_finite
      (fun _ : Unit ↦ 1) (by simp) (by simp) A model.dependencyGraph (by simp [hA])
      (fun _ ↦ 0) (by simp) (by simp) (by simp [hA])
  simpa only [A, Set.mem_ofPred_eq,
    ite_eq_left (show ∀ e, ¬model.Holds (fun _ ↦ false) e from good),
    sub_zero, Finset.prod_const_one] using h

end Cslib.Algorithms.Lean.MoserTardos
