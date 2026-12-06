/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.Determinization
import CSLibExt.Computability.Automata.Register.OneRegisterWQO

namespace Cslib.Automata.Register.Tests

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Partial register semantics sanity check -/

-- Evaluating a guard that references register 0 on an undefined (`none`) valuation fails.
example : ¬QFFormula.evalPartial (eqStructure ℕ) (fun _ : Fin 1 => none) 0
    (.eq none (some 0)) := by
  rintro ⟨hdef, -⟩
  have h0 := hdef 0 (by simp [QFFormula.usedRegs])
  cases h0

/-! ### Concrete Paper Example 2: "the first atom appears again later" (1-DRA) -/

/-- States for Example 2 ("the first atom appears again later"). -/
private inductive Ex2State
  | start
  | seen
  | matched
  deriving DecidableEq

private instance : Finite Ex2State :=
  Finite.of_equiv (Fin 3)
    { toFun := fun
        | ⟨0, _⟩ => .start
        | ⟨1, _⟩ => .seen
        | ⟨2, _⟩ => .matched
      invFun := fun
        | .start => ⟨0, by decide⟩
        | .seen => ⟨1, by decide⟩
        | .matched => ⟨2, by decide⟩
      left_inv := by
        rintro ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | i + 3, hi => omega
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Concrete 1-DRA recognizing Example 2 over equality atoms `ℕ` (unit finite label alphabet):
words whose first atom occurs again at some later position. -/
private def ex2DRA : RegisterAutomaton (eqStructure ℕ) Unit Ex2State 1 where
  init := {.start}
  accept := {.matched}
  rules :=
    { ⟨.start, (), .top, some 0, .seen⟩,
      ⟨.seen, (), .neg (.eq none (some 0)), none, .seen⟩,
      ⟨.seen, (), .eq none (some 0), none, .matched⟩,
      ⟨.matched, (), .top, none, .matched⟩ }
  rules_finite := by
    refine (Set.finite_singleton _).union ((Set.finite_singleton _).union
      ((Set.finite_singleton _).union (Set.finite_singleton _)))

private theorem ex2DRA_isDeterministic : ex2DRA.IsDeterministic := by
  refine ⟨⟨.start, rfl, fun _ h => h⟩, ?_⟩
  intro t₁ ht₁ t₂ ht₂ hsrc _ hsat
  rcases ht₁ with rfl | rfl | rfl | rfl <;> rcases ht₂ with rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (cases hsrc; done)
    | (obtain ⟨reg, x, h⟩ := hsat; simp [QFFormula.evalTotal] at h)

-- Word `[((), 5), ((), 3), ((), 5)]` is accepted by `ex2DRA`.
example : [((), 5), ((), 3), ((), 5)] ∈ ex2DRA.language := by
  let c1 : Config Ex2State ℕ 1 := ⟨.seen, fun _ => some 5⟩
  let c2 : Config Ex2State ℕ 1 := ⟨.matched, fun _ => some 5⟩
  have h1 : ex2DRA.Step (Config.init .start) ((), 5) c1 :=
    ⟨⟨.start, (), .top, some 0, .seen⟩, Or.inl rfl, rfl, rfl, rfl,
      ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩,
      funext fun i => by rw [Fin.eq_zero i]; rfl⟩
  have h2 : ex2DRA.Step c1 ((), 3) c1 :=
    ⟨⟨.seen, (), .neg (.eq none (some 0)), none, .seen⟩, Or.inr (Or.inl rfl), rfl, rfl, rfl,
      ⟨fun i _ => by rw [Fin.eq_zero i]; rfl, by change (3 : ℕ) ≠ 5; decide⟩, rfl⟩
  have h3 : ex2DRA.Step c1 ((), 5) c2 :=
    ⟨⟨.seen, (), .eq none (some 0), none, .matched⟩, Or.inr (Or.inr (Or.inl rfl)),
      rfl, rfl, rfl, ⟨fun i _ => by rw [Fin.eq_zero i]; rfl, rfl⟩, rfl⟩
  exact ⟨c2, ⟨.start, rfl, .cons h1 (.cons h2 (.cons h3 (.nil c2)))⟩, rfl⟩

-- Example 2's language is DRA-recognizable, hence its complement is also DRA-recognizable,
-- and its Myhill–Nerode quotient is orbit-finite (Theorem 3).
example : IsDRARecognizable (eqStructure ℕ) ex2DRA.language :=
  isDRARecognizable_of_finite Nat.zero_lt_one ex2DRA ex2DRA_isDeterministic

example : IsDRARecognizable (eqStructure ℕ) ex2DRA.languageᶜ :=
  (isDRARecognizable_of_finite Nat.zero_lt_one ex2DRA ex2DRA_isDeterministic).compl

example :
    ∃ hL : IsEquivariantLang (Equiv.Perm ℕ) ex2DRA.language,
      OrbitFinite (Equiv.Perm ℕ) ℕ (Set.univ : Set (DataNerodeClass ex2DRA.language hL)) := by
  have hEqv : IsEquivariantLang (Equiv.Perm ℕ) ex2DRA.language := fun π =>
    ex2DRA.language_equivariant ((RelAut.eqAutEquivPerm ℕ).symm π)
  exact ⟨hEqv, (draRecognizable_iff_orbitFinite_nerodeClass hEqv).mp
    (isDRARecognizable_of_finite Nat.zero_lt_one ex2DRA ex2DRA_isDeterministic)⟩

/-! ### Theorem 1 & Theorem 2 end-to-end instantiations -/

-- Theorem 1 (`nra_and_coNra_imp_dra`): any language over equality atoms that is in NRA ∩ co-NRA
-- collapses to DRA together with its complement.
example {L : Language (Unit × ℕ)}
    (h1 : IsNRARecognizable (eqStructure ℕ) L)
    (h2 : IsNRARecognizable (eqStructure ℕ) Lᶜ) :
    IsDRARecognizable (eqStructure ℕ) L ∧ IsDRARecognizable (eqStructure ℕ) Lᶜ :=
  nra_and_coNra_imp_dra h1 h2

-- Theorem 1 equivalence (`draRecognizable_iff_nra_and_coNra`): `DRA = NRA ∩ co-NRA`.
example {L : Language (Unit × ℕ)} :
    IsDRARecognizable (eqStructure ℕ) L ↔
      IsNRARecognizable (eqStructure ℕ) L ∧ IsNRARecognizable (eqStructure ℕ) Lᶜ :=
  draRecognizable_iff_nra_and_coNra

-- Theorem 2 (`oneNra_and_coOneNra_imp_orbitFiniteDA`) instantiated via `admitsWQO_eqStructure`:
-- any language in 1-NRA ∩ co-1-NRA over equality atoms has an orbit-finite deterministic automaton.
example {L : Language (Unit × ℕ)}
    (h1 : IsOneNRARecognizable (eqStructure ℕ) L)
    (h2 : IsOneNRARecognizable (eqStructure ℕ) Lᶜ) :
    ∃ (Q : Type) (_ : MulAction (RelAut (eqStructure ℕ)) Q)
      (D : OrbitFiniteDA (RelAut (eqStructure ℕ)) ℕ Unit Q), D.accepts = L :=
  oneNra_and_coOneNra_imp_orbitFiniteDA (admitsWQO_eqStructure ℕ) h1 h2

/-! ### Corollary 1 & Section 7 truncated powerset automaton on a universal URA -/

/-- A trivial universal 1-register URA over `(ℕ, =)` accepting all words. -/
private def univURA : RegisterAutomaton (eqStructure ℕ) Unit Unit 1 where
  init := {()}
  accept := {()}
  rules := {⟨(), (), .top, none, ()⟩}
  rules_finite := Set.finite_singleton _

private theorem univURA_isUnambiguous : univURA.IsUnambiguous := by
  intro w cs₁ cs₂ h₁ h₂
  have hlen : cs₁.length = cs₂.length := h₁.1.1.trans h₂.1.1.symm
  have hall : ∀ (cs : List (Config Unit ℕ 1)), univURA.IsRunTrace w cs →
      ∀ (i : ℕ) (hi : i < cs.length), cs[i]'hi = Config.init () := by
    intro cs htr i hi
    induction i with
    | zero =>
      obtain ⟨_, _, h0⟩ := htr.2.1
      exact h0
    | succ i ih =>
      have hi' : i < w.length := by have := htr.1; omega
      have hprev := ih (by omega)
      obtain ⟨t, ht, -, -, -, -, hregs⟩ := htr.2.2 i hi'
      change t = ⟨(), (), .top, none, ()⟩ at ht
      subst ht
      refine Config.ext rfl ?_
      rw [hregs, hprev]
      rfl
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  rw [hall cs₁ h₁.1 i hi₁, hall cs₂ h₂.1 i hi₂]

private theorem univURA_language : univURA.language = Set.univ := by
  ext w
  constructor
  · intro _; exact Set.mem_univ w
  · intro _
    refine ⟨Config.init (), ⟨(), rfl, ?_⟩, rfl⟩
    induction w with
    | nil => exact .nil _
    | cons p w ih =>
      exact .cons ⟨⟨(), (), .top, none, ()⟩, rfl, rfl, rfl, rfl,
        ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩, rfl⟩ (ih (Set.mem_univ w))

-- Corollary 1 bounds the reachable configurations of `univURA` along every word, and the truncated
-- powerset automaton `truncatedPowersetDA` is universal iff `univURA` is universal.
example (w : List (Unit × ℕ)) :
    Nat.card (univURA.reachable w) ≤ partitionSizeBound (Nat.card Unit * (1 + 1) ^ 1) 1 := by
  refine ura_reachable_card_le univURA univURA_isUnambiguous ?_ univURA_language w
  intro _ c _
  exact ⟨[], c, .nil c, rfl⟩

example :
    (truncatedPowersetDA univURA (partitionSizeBound (Nat.card Unit * (1 + 1) ^ 1) 1)).accepts =
      Set.univ := by
  have hne : ∀ w, ∀ c ∈ univURA.reachable w,
      (univURA.configLang c : Set (List (Unit × ℕ))).Nonempty :=
    fun _ c _ => ⟨[], c, .nil c, rfl⟩
  exact (truncatedPowersetDA_universal_iff univURA univURA_isUnambiguous hne).mp univURA_language

end Cslib.Automata.Register.Tests
