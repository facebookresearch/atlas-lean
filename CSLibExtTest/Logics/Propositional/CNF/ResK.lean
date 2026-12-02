/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.CNF.ResK

namespace Cslib.Logic.LegacyPL.ResK

private def pos : Nat × Bool := (0, true)
private def neg : Nat × Bool := (0, false)
private def q : Nat × Bool := (1, true)
private def positive : DNF := {{pos}}
private def negative : DNF := {{neg}}
private def rhs : DNF := {{q}}
private def term : Term := {pos, q}

-- A pair of opposing unit clauses has a three-line refutation.
private def unitConflict : CNF := [[pos], [neg]]

private theorem positive_step : Step unitConflict [] positive := by
  change Step unitConflict [] {{pos}}
  have h : [pos] ∈ unitConflict := by simp [unitConflict]
  simpa [DNF.ofClause] using (Step.ax (earlier := []) h)

private theorem negative_step : Step unitConflict [positive] negative := by
  have h : [neg] ∈ unitConflict := by simp [unitConflict]
  simpa [negative, DNF.ofClause] using (Step.ax (earlier := [positive]) h)

private def unitRefutation : Refutation unitConflict 1 where
  earlier := [positive, negative]
  valid := by
    have hp : IsProof unitConflict 1 [positive] :=
      IsProof.nil.snoc positive_step (by simp [DNF.WidthLE, positive])
    have hpq : IsProof unitConflict 1 [positive, negative] :=
      hp.snoc negative_step (by simp [DNF.WidthLE, negative])
    have hc : Step unitConflict [positive, negative] ((∅ : DNF) ∪ ∅) :=
      Step.cut (t := {pos}) (by simp) (by simp [positive]) (by simp [Term.negatedDNF, pos, neg,
        negative])
    exact hpq.snoc (by simpa using hc) (by simp [DNF.WidthLE])

example : unitRefutation.size = 3 := rfl

example : ¬ CNFSat unitConflict := unitRefutation.not_cnfSat

-- Two earlier lines with the same (empty) context permit introducing a two-literal term.
example : Step [] [positive, rhs] (insert term (∅ : DNF)) := by
  apply Step.andIntro
  · simp [term]
  · intro l hl
    rcases (show l = pos ∨ l = q by simpa [term] using hl) with rfl | rfl
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

example : Step [] [insert term (∅ : DNF)] positive :=
  Step.andElim (t := term) (by simp [term]) (List.mem_cons_self ..)

example : Step [] [positive] (insert {q} positive) :=
  Step.weaken (List.mem_cons_self ..)

-- Width counts literals per term, not the count of singleton disjuncts.
example : (positive ∪ rhs).WidthLE 1 := by
  simp [DNF.WidthLE, positive, rhs]

example : ¬ (insert term (∅ : DNF)).WidthLE 1 := by
  intro h
  have h' : term.card ≤ 1 := h term (by simp)
  have hc : term.card = 2 := by decide
  omega

-- A nonempty disjunction containing the empty conjunction is true, not false.
example (a : Nat → Bool) : DNF.Satisfies a ({∅} : DNF) :=
  ⟨∅, by simp, by simp [Term.Satisfies]⟩

-- A cut on a two-literal term consumes one premise with both negations as disjuncts.
example : Step [] [insert term (∅ : DNF), term.negatedDNF] (∅ : DNF) := by
  have h : Step [] [insert term (∅ : DNF), term.negatedDNF] ((∅ : DNF) ∪ ∅) :=
    Step.cut (t := term) (by simp [term]) (List.mem_cons_self ..) (by simp)
  simpa using h

-- Rule premises cannot be supplied by the very line they would justify.
example (F : DNF) : ¬ Step [] [] F := by
  intro h
  cases h with
  | ax h => simp at h
  | weaken h => simp at h
  | andIntro hn h =>
      obtain ⟨l, hl⟩ := hn
      have hp := h l hl
      simp at hp
  | andElim _ h => simp at h
  | cut _ h _ => simp at h

-- The bridge accepts the ordinary resolution proof without changing its input CNF.
example : Nonempty (Refutation unitConflict 1) := by
  apply (refutable_iff_not_cnfSat (by decide)).mpr
  apply CNF.not_cnfSat_of_resolutionDerivable_nil
  have hp : unitConflict.ResolutionDerivable [pos] := .ax (by simp [unitConflict])
  have hn : unitConflict.ResolutionDerivable [neg] := .ax (by simp [unitConflict])
  have h := CNF.ResolutionDerivable.resolve 0 hp hn (by simp [pos]) (by simp [neg])
  simpa [CNFClause.resolvent, pos, neg] using h

end Cslib.Logic.LegacyPL.ResK
