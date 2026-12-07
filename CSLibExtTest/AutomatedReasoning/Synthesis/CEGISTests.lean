/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.AutomatedReasoning.Synthesis.CEGIS
import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring
  FirstOrder.Language.Structure

universe w

namespace Cslib.Synthesis

/-- T1 correctness relation. -/
def t1Ok (c : Fin 4) (x : Fin 3) : Prop :=
  (c.val * x.val) % 3 = x.val % 3

instance t1OkDec (c : Fin 4) (x : Fin 3) : Decidable (t1Ok c x) := by
  unfold t1Ok
  infer_instance

def t1Candidates : List (Fin 4) := [0, 1, 2, 3]

def t1Inputs : List (Fin 3) := [0, 1, 2]

theorem t1Candidates_complete : ∀ c : Fin 4, c ∈ t1Candidates := by decide

theorem t1Inputs_complete : ∀ x : Fin 3, x ∈ t1Inputs := by decide

def t1Synth (E : List (Fin 3)) : Option (Fin 4) :=
  t1Candidates.find? fun c => E.all fun x => decide (t1Ok c x)

def t1Verify (c : Fin 4) : Option (Fin 3) :=
  t1Inputs.find? fun x => !decide (t1Ok c x)

def t1Space : Finset (Fin 4) := Finset.univ

theorem t1Synth_spec : SynthSpec ↑t1Space t1Ok t1Synth := by
  constructor
  · intro E c hc
    simp only [t1Synth] at hc
    have htrue := List.find?_some hc
    rw [List.all_eq_true] at htrue
    exact ⟨Finset.mem_univ c, fun x hx => of_decide_eq_true (htrue x hx)⟩
  · intro E hc c _
    simp only [t1Synth] at hc
    rw [List.find?_eq_none] at hc
    have hneg := hc c (t1Candidates_complete c)
    have hfalse : E.all (fun x => decide (t1Ok c x)) = false := by
      cases he : E.all (fun x => decide (t1Ok c x)) with
      | true => exact False.elim (hneg he)
      | false => rfl
    rw [List.all_eq_false] at hfalse
    obtain ⟨x, hxE, hx⟩ := hfalse
    have hdec : decide (t1Ok c x) = false := by
      cases he : decide (t1Ok c x) with
      | true => exact False.elim (hx he)
      | false => rfl
    exact ⟨x, hxE, of_decide_eq_false hdec⟩

theorem t1Verify_spec : VerifySpec t1Ok t1Verify := by
  constructor
  · intro c hc x
    simp only [t1Verify] at hc
    rw [List.find?_eq_none] at hc
    have hneg := hc x (t1Inputs_complete x)
    have htrue : decide (t1Ok c x) = true := by
      cases he : decide (t1Ok c x) with
      | true => rfl
      | false => simp [he] at hneg
    exact of_decide_eq_true htrue
  · intro c x hc
    simp only [t1Verify] at hc
    have htrue := List.find?_some hc
    have hfalse : decide (t1Ok c x) = false := by
      cases he : decide (t1Ok c x) with
      | true => simp [he] at htrue
      | false => rfl
    exact of_decide_eq_false hfalse

theorem t1_cegis : cegis t1Synth t1Verify 5 [] = .solution 1 := by decide

theorem t1_correct : (1 : Fin 4) ∈ ↑t1Space ∧ ∀ x, t1Ok 1 x :=
  cegis_sound_solution t1Synth_spec t1Verify_spec t1_cegis

theorem t1_zero_fails : ∃ x, ¬ t1Ok 0 x := ⟨1, by decide⟩

def t2Synth : List (Fin 3) → Option (Fin 4) := fun _ => none

theorem t2Synth_spec : SynthSpec ↑(∅ : Finset (Fin 4)) t1Ok t2Synth := by
  constructor
  · intro E c hc
    simp [t2Synth] at hc
  · intro E _ c hcS
    simp at hcS

theorem t2_cegis : cegis t2Synth t1Verify 1 [] = .noSolution := rfl

theorem t2_no_solution : ¬ ∃ c ∈ ↑(∅ : Finset (Fin 4)), ∀ x, t1Ok c x :=
  cegis_sound_noSolution t2Synth_spec t2_cegis

theorem t3_zero : cegis t1Synth t1Verify 0 [] = .outOfFuel := rfl

theorem t3_one : cegis t1Synth t1Verify 1 [] = .outOfFuel := by decide

theorem t3_first_candidate : t1Synth [] = some 0 := by decide

theorem t3_first_fails : t1Verify 0 = some 1 := by decide

instance ringFunctionsDecEq (n : ℕ) : DecidableEq (ring.Functions n) := by
  show DecidableEq (ringFunc n)
  infer_instance

instance t4Compatible : CompatibleRing (ZMod 3) := compatibleRingOfRing (ZMod 3)

def exVar : ring.Term (Fin 1) := Term.var 0

def exAdd : ring.Term (Fin 1) := Term.var 0 + Term.var 0

def exMul : ring.Term (Fin 1) := Term.var 0 * Term.var 0

def exZero : ring.Term (Fin 1) := 0

def exGrammar : Finset (ring.Term (Fin 1)) := {exVar, exAdd, exMul, exZero}

def exFnSym : (ring.sum (fnSymbolLanguage 1)).Functions 1 :=
  Sum.inr (PLift.up rfl)

def exAddSym : (ring.sum (fnSymbolLanguage 1)).Functions 2 :=
  Sum.inl addFunc

def exFuncTerm : (ring.sum (fnSymbolLanguage 1)).Term (Fin 1) :=
  Functions.apply₁ exFnSym (Term.var 0)

def exAddTerm : (ring.sum (fnSymbolLanguage 1)).Term (Fin 1) :=
  Functions.apply₂ exAddSym (Term.var 0) (Term.var 0)

def exSpec : (ring.sum (fnSymbolLanguage 1)).Formula (Fin 1) :=
  exFuncTerm.equal exAddTerm

def exInstance : SyGuSInstance ring 1 1 where
  T := ∅
  G := ↑exGrammar
  φ := exSpec

def t4Ok (c : ring.Term (Fin 1)) (x : Fin 1 → ZMod 3) : Prop :=
  c.realize ![x 0] = x 0 + x 0

instance t4OkDec (c : ring.Term (Fin 1)) (x : Fin 1 → ZMod 3) :
    Decidable (t4Ok c x) := by
  unfold t4Ok
  infer_instance

theorem funMap_exFnSym {M : Type w} [ring.Structure M]
    (c : ring.Term (Fin 1)) (xs : Fin 1 → M) :
    (letI _ : (fnSymbolLanguage 1).Structure M := interpretFn c;
      funMap exFnSym xs) = c.realize xs := rfl

theorem t4SatisfiedIn_iff (c : ring.Term (Fin 1)) :
    exInstance.SatisfiedIn (ZMod 3) c ↔ ∀ x, t4Ok c x := by
  constructor
  · intro h x
    unfold SyGuSInstance.SatisfiedIn exInstance at h
    have hx := h x
    simp only [exSpec, exFuncTerm, exAddTerm, Formula.realize_equal] at hx
    simp only [Term.realize_functions_apply₁,
      Term.realize_functions_apply₂, Term.realize_var] at hx
    rw [funMap_exFnSym] at hx
    simp only [exAddSym, funMap_sumInl] at hx
    simp only [Fin.isValue, CompatibleRing.funMap_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, t4Ok, Nat.succ_eq_add_one,
      Nat.reduceAdd] at hx ⊢
    exact hx
  · intro h
    unfold SyGuSInstance.SatisfiedIn exInstance
    intro x
    have hx := h x
    simp only [exSpec, exFuncTerm, exAddTerm, Formula.realize_equal]
    simp only [Term.realize_functions_apply₁,
      Term.realize_functions_apply₂, Term.realize_var]
    rw [funMap_exFnSym]
    simp only [exAddSym, funMap_sumInl]
    simp only [t4Ok, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
      CompatibleRing.funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx ⊢
    exact hx

theorem t4_add_satisfied : exInstance.SatisfiedIn (ZMod 3) exAdd := by
  rw [t4SatisfiedIn_iff]
  intro x
  simp [t4Ok, exAdd]

theorem t4_mul_fails : ¬ exInstance.SatisfiedIn (ZMod 3) exMul := by
  rw [t4SatisfiedIn_iff]
  intro h
  have hx := h (fun _ => 1)
  simp [t4Ok, exMul] at hx

def t4Candidates : List (ring.Term (Fin 1)) := [exVar, exAdd, exMul, exZero]

theorem t4Candidates_of_mem {c : ring.Term (Fin 1)} (hc : c ∈ exGrammar) :
    c ∈ t4Candidates := by
  simp only [exGrammar, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [t4Candidates]

theorem t4Mem_of_candidate {c : ring.Term (Fin 1)} (hc : c ∈ t4Candidates) :
    c ∈ exGrammar := by
  simp only [t4Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [exGrammar]

def t4Inputs : List (Fin 1 → ZMod 3) := [fun _ => 0, fun _ => 1, fun _ => 2]

theorem t4Inputs_complete : ∀ x : Fin 1 → ZMod 3, x ∈ t4Inputs := by decide

def t4Synth (E : List (Fin 1 → ZMod 3)) : Option (ring.Term (Fin 1)) :=
  t4Candidates.find? fun c => E.all fun x => decide (t4Ok c x)

def t4Verify (c : ring.Term (Fin 1)) : Option (Fin 1 → ZMod 3) :=
  t4Inputs.find? fun x => !decide (t4Ok c x)

theorem t4Synth_spec : SynthSpec ↑exGrammar t4Ok t4Synth := by
  constructor
  · intro E c hc
    simp only [t4Synth] at hc
    have hmem := List.mem_of_find?_eq_some hc
    have htrue := List.find?_some hc
    rw [List.all_eq_true] at htrue
    exact ⟨t4Mem_of_candidate hmem,
      fun x hx => of_decide_eq_true (htrue x hx)⟩
  · intro E hc c hcS
    simp only [t4Synth] at hc
    rw [List.find?_eq_none] at hc
    have hneg := hc c (t4Candidates_of_mem hcS)
    have hfalse : E.all (fun x => decide (t4Ok c x)) = false := by
      cases he : E.all (fun x => decide (t4Ok c x)) with
      | true => exact False.elim (hneg he)
      | false => rfl
    rw [List.all_eq_false] at hfalse
    obtain ⟨x, hxE, hx⟩ := hfalse
    have hdec : decide (t4Ok c x) = false := by
      cases he : decide (t4Ok c x) with
      | true => exact False.elim (hx he)
      | false => rfl
    exact ⟨x, hxE, of_decide_eq_false hdec⟩

theorem t4Verify_spec : VerifySpec t4Ok t4Verify := by
  constructor
  · intro c hc x
    simp only [t4Verify] at hc
    rw [List.find?_eq_none] at hc
    have hneg := hc x (t4Inputs_complete x)
    have htrue : decide (t4Ok c x) = true := by
      cases he : decide (t4Ok c x) with
      | true => rfl
      | false => simp [he] at hneg
    exact of_decide_eq_true htrue
  · intro c x hc
    simp only [t4Verify] at hc
    have htrue := List.find?_some hc
    have hfalse : decide (t4Ok c x) = false := by
      cases he : decide (t4Ok c x) with
      | true => simp [he] at htrue
      | false => rfl
    exact of_decide_eq_false hfalse

theorem t4_cegis : cegis t4Synth t4Verify 5 [] = .solution exAdd := by decide

theorem exAdd_isSolution : exInstance.IsSolution exAdd := by
  constructor
  · simp [exInstance, exGrammar]
  · intro M _ _ _
    unfold SyGuSInstance.SatisfiedIn exInstance
    intro x
    simp only [exSpec, exFuncTerm, exAddTerm, Formula.realize_equal]
    simp only [Term.realize_functions_apply₁,
      Term.realize_functions_apply₂, Term.realize_var]
    rw [funMap_exFnSym]
    simp only [exAddSym, funMap_sumInl]
    simp only [exAdd, add_def, Term.realize_functions_apply₂,
      Term.realize_var, Matrix.cons_val_fin_one]

def t5Synth : List Unit → Option Empty := fun _ => none

def t5Verify : Empty → Option Unit := fun e => e.elim

theorem t5Synth_spec : SynthSpec (∅ : Set Empty) (fun _ _ => True) t5Synth := by
  constructor
  · intro E c hc
    simp [t5Synth] at hc
  · intro E _ c _
    exact Empty.elim c

theorem t5Verify_spec : VerifySpec (fun _ _ => True) t5Verify := by
  constructor
  · intro c _
    exact Empty.elim c
  · intro c _ _
    exact Empty.elim c

theorem t5_cegis : cegis t5Synth t5Verify 1 [] = .noSolution := rfl

theorem t5_no_solution : ¬ ∃ c ∈ (∅ : Set Empty), ∀ _ : Unit, True :=
  (cegis_sound t5Synth_spec t5Verify_spec).2 t5_cegis

end Cslib.Synthesis
