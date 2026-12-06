/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.DistanceExamples

namespace Cslib.Automata.Register.DistanceExamplesTests

open Cslib.Automata.Register

/-! ### Membership in Example 5 -/

-- `k = 3`: in `7 0 7` the third last letter equals the last letter.
example : [((), 7), ((), 0), ((), 7)] ∈ (kthLastEqLast 3 : Language (Unit × ℕ)) :=
  ⟨[], ((), 7), [((), 0)], ((), 7), rfl, rfl, rfl⟩

-- `7 7 0`: the third last letter differs from the last letter, so the word lies in the
-- complement (it is long, so it lies in the `≠` part).
example : [((), 7), ((), 7), ((), 0)] ∉ (kthLastEqLast 3 : Language (Unit × ℕ)) := by
  rw [kthLastEqLast, mem_kthLastRel_iff_getElem (by decide)]
  simp

example : [((), 7), ((), 7), ((), 0)] ∈ (kthLastRel (· ≠ ·) 3 : Language (Unit × ℕ)) :=
  ⟨[], ((), 7), [((), 7)], ((), 0), rfl, rfl, by decide⟩

-- Asymmetry: `7 0 7` and `0 7 7` both end in `7` but only the first lies in `L₃`; `0 7 7` lies in
-- `L₂`.
example : [((), 0), ((), 7), ((), 7)] ∉ (kthLastEqLast 3 : Language (Unit × ℕ)) := by
  rw [kthLastEqLast, mem_kthLastRel_iff_getElem (by decide)]
  simp

example : [((), 0), ((), 7), ((), 7)] ∈ (kthLastEqLast 2 : Language (Unit × ℕ)) :=
  ⟨[((), 0)], ((), 7), [], ((), 7), rfl, rfl, rfl⟩

-- Only the `k`-th last position matters: `5 7 0 7` lies in `L₃`.
example : [((), 5), ((), 7), ((), 0), ((), 7)] ∈ (kthLastEqLast 3 : Language (Unit × ℕ)) :=
  ⟨[((), 5)], ((), 7), [((), 0)], ((), 7), rfl, rfl, rfl⟩

-- Short words, including the empty word, are never in `L₃` and always in its complement.
example : ([] : List (Unit × ℕ)) ∉ (kthLastEqLast 3 : Language (Unit × ℕ)) := by
  rw [kthLastEqLast, mem_kthLastRel_iff_getElem (by decide)]
  simp

example : ([] : List (Unit × ℕ)) ∈ (kthLastEqLast 3 : Language (Unit × ℕ))ᶜ := by
  rw [compl_kthLastEqLast (by decide), Language.mem_add]
  exact Or.inr (mem_shortWords.mpr (by decide))

example : [((), 7), ((), 7)] ∈ (kthLastEqLast 3 : Language (Unit × ℕ))ᶜ := by
  rw [compl_kthLastEqLast (by decide), Language.mem_add]
  exact Or.inr (mem_shortWords.mpr (by decide))

/-! ### The automata -/

example : [((), 7), ((), 0), ((), 7)] ∈
    (kthChainNRA (eqStructure ℕ) Unit (regEqGuard eqSig) 3).language := by
  rw [kthChainNRA_eq_language (by decide)]
  exact ⟨[], ((), 7), [((), 0)], ((), 7), rfl, rfl, rfl⟩

example : [((), 7), ((), 7), ((), 0)] ∉
    (kthChainNRA (eqStructure ℕ) Unit (regEqGuard eqSig) 3).language := by
  rw [kthChainNRA_eq_language (by decide), kthLastEqLast, mem_kthLastRel_iff_getElem (by decide)]
  simp

example : ([] : List (Unit × ℕ)) ∈ (shortWordsNRA (eqStructure ℕ) Unit 3 (by decide)).language := by
  rw [shortWordsNRA_language]
  exact mem_shortWords.mpr (by decide)

example : [((), 1), ((), 2), ((), 3)] ∉
    (shortWordsNRA (eqStructure ℕ) Unit 3 (by decide)).language := by
  rw [shortWordsNRA_language, mem_shortWords]
  decide

-- The deterministic automaton with `k` registers agrees with the chain automaton.
example :
    [((), 7), ((), 0), ((), 7)] ∈ (kthLastDRA (eqStructure ℕ) Unit 3 (by decide)).language := by
  rw [kthLastDRA_language]
  exact ⟨[], ((), 7), [((), 0)], ((), 7), rfl, rfl, rfl⟩

example : (kthLastDRA (eqStructure ℕ) Unit 3 (by decide)).language =
    (kthChainNRA (eqStructure ℕ) Unit (regEqGuard eqSig) 3).language := by
  rw [kthLastDRA_language, kthChainNRA_eq_language (by decide)]

example : (kthLastDRA (eqStructure ℕ) Unit 3 (by decide)).IsDeterministic :=
  kthLastDRA_isDeterministic _

-- An explicit run of the deterministic automaton on `7 0 7` for `k = 3`, independent of the
-- language theorem: it ends in an accepting state.
example :
    [((), 7), ((), 0), ((), 7)] ∈ (kthLastDRA (eqStructure ℕ) Unit 3 (by decide)).language := by
  let A := kthLastDRA (eqStructure ℕ) Unit 3 (by decide)
  let r₁ : Fin 3 → Option ℕ := Config.update (fun _ => none) (some 0) 7
  let r₂ : Fin 3 → Option ℕ := Config.update r₁ (some 1) 0
  let r₃ : Fin 3 → Option ℕ := Config.update r₂ (some 2) 7
  have h1 : A.Step (Config.init (0, false, false)) ((), 7) ⟨(1, false, false), r₁⟩ :=
    ⟨_, mem_kthLastDRA_rules.mpr ⟨(), 0, false, Or.inl rfl⟩, rfl, rfl, rfl, QFFormula.evalPartial_top _ _,
      rfl⟩
  have h2 : A.Step ⟨(1, false, false), r₁⟩ ((), 0) ⟨(2, true, false), r₂⟩ :=
    ⟨_, mem_kthLastDRA_rules.mpr ⟨(), 1, false, Or.inl rfl⟩, rfl, rfl, rfl, QFFormula.evalPartial_top _ _,
      rfl⟩
  have h3 : A.Step ⟨(2, true, false), r₂⟩ ((), 7) ⟨(0, true, true), r₃⟩ :=
    ⟨_, mem_kthLastDRA_rules.mpr ⟨(), 2, false, Or.inr (Or.inl rfl)⟩, rfl, rfl, rfl,
      evalPartial_regEqAt.mpr (by decide), rfl⟩
  exact (A.mem_language_iff _).mpr ⟨_, rfl, _, .cons h1 (.cons h2 (.cons h3 (.nil _))), rfl⟩

-- The deterministic construction uses only equality guards, so it also works over `(ℚ, ≤)`.
example : ∃ (Q : Type) (_ : Finite Q) (A : RegisterAutomaton (orderStructure ℚ) Unit Q 4),
    A.IsDeterministic ∧ A.language = (kthLastEqLast 4 : Language (Unit × ℚ)) :=
  exists_kRegister_dra_kthLastEqLast (by decide)

/-! ### Recognizability -/

example : IsOneNRARecognizable (eqStructure ℕ) (kthLastEqLast 3 : Language (Unit × ℕ)) :=
  isOneNRARecognizable_kthLastEqLast (by decide)

example : IsOneNRARecognizable (eqStructure ℕ) (kthLastEqLast 3 : Language (Unit × ℕ))ᶜ :=
  isOneNRARecognizable_compl_kthLastEqLast (by decide)

example (k : ℕ) (hk : 2 ≤ k) :
    IsDRARecognizable (eqStructure ℕ) (kthLastEqLast k : Language (Unit × ℕ)) ∧
      IsDRARecognizable (eqStructure ℕ) (kthLastEqLast k : Language (Unit × ℕ))ᶜ :=
  isDRARecognizable_kthLastEqLast hk

-- The constructions only use equality guards, so they also run over ordered atoms.
example : IsOneNRARecognizable (orderStructure ℚ) (kthLastEqLast 4 : Language (Unit × ℚ))ᶜ :=
  isOneNRARecognizable_compl_kthLastEqLast (by decide)

end Cslib.Automata.Register.DistanceExamplesTests
