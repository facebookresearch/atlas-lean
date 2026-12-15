/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.ProofAutomatability

/-! # Examples for time-bounded proof search -/

namespace CSLibExtTest.Logics.Propositional.ProofAutomatability

open Computability (Encoding)
open Cslib.Logic.LegacyPL (CNF CNFSat)
open Cslib.Complexity.ProofAutomatability
open Turing (TM2ComputableAux TM2OutputsInTime)

variable {e : Encoding CNF Bool} {P Q : CNFRefutationSystem e} {F : CNF}

example (hF : ¬ CNFSat F) (h : P.prove [] = e.encode F) :
    shortestProofLength P F hF = 0 :=
  Nat.eq_zero_of_le_zero ((shortestProofLength_spec P F hF).2 [] h)

private theorem shortest_one (hF : ¬ CNFSat F) (h : P.prove [true] = e.encode F)
    (hn : P.prove [] ≠ e.encode F) : shortestProofLength P F hF = 1 := by
  have hl : shortestProofLength P F hF ≤ 1 := (shortestProofLength_spec P F hF).2 [true] h
  refine le_antisymm hl (Nat.pos_of_ne_zero ?_)
  intro hzero
  obtain ⟨w, hw, hlen⟩ := (shortestProofLength_spec P F hF).1
  have he : w = [] := List.length_eq_zero_iff.mp (hlen.trans hzero)
  exact hn (he ▸ hw)

-- The exact-language requirement must reject satisfiable conclusions, not just include all
-- unsatisfiable ones.
example (hF : CNFSat F) (w : List Bool) : P.prove w ≠ e.encode F := by
  intro h
  obtain ⟨F', hF', henc⟩ := P.mem_iff_exists_proof.mpr ⟨w, h⟩
  exact hF' ((e.encode_injective henc).symm ▸ hF)

-- The shortest proof may have different lengths in P and Q. Even when the shortest Q proof
-- is empty, the promised time in this example is t(|F| + 1), not t(|F|).
example {t : ℕ → ℕ} (h : FindsProofsWithin P Q t) (hF : ¬ CNFSat F)
    (hP : P.prove [true] = e.encode F) (hnP : P.prove [] ≠ e.encode F)
    (hQ : Q.prove [] = e.encode F) : shortestProofLength Q F hF = 0 ∧
    ∃ m : TM2ComputableAux Bool Bool, ∃ w : List Bool, Q.prove w = e.encode F ∧
      Nonempty (TM2OutputsInTime m.tm ((e.encode F).map m.inputAlphabet.symm)
        (some (w.map m.outputAlphabet.symm)) (t ((e.encode F).length + 1))) := by
  refine ⟨Nat.eq_zero_of_le_zero ((shortestProofLength_spec Q F hF).2 [] hQ), ?_⟩
  obtain ⟨m, hm⟩ := h
  obtain ⟨w, hw, hr⟩ := hm F hF
  exact ⟨m, w, hw, by simpa only [shortest_one hF hP hnP] using hr⟩

-- A real within-time machine run cannot have an initial configuration that is already halted.
-- The CNF containing the empty clause forces a run, so a zero budget cannot automate any system.
example : ¬ AutomatableInTime P (fun _ ↦ 0) := by
  intro h
  obtain ⟨m, hm⟩ := h
  have hF : ¬ CNFSat ([[]] : CNF) := by simp [CNFSat]
  obtain ⟨w, _, ⟨run⟩⟩ := hm [[]] hF
  have hz : run.steps = 0 := Nat.eq_zero_of_le_zero run.steps_le_m
  have he := run.evals_in_steps
  rw [hz, Function.iterate_zero] at he
  have hcfg := Option.some.inj he
  have hl := congrArg (fun c : m.tm.Cfg ↦ c.l) hcfg
  simp [Turing.initList, Turing.haltList] at hl

-- It is legal to choose the original system in the weak variant.
example (h : Automatable P) : WeaklyAutomatable P := by
  obtain ⟨p, hp⟩ := h
  exact ⟨P, p, hp⟩

end CSLibExtTest.Logics.Propositional.ProofAutomatability
