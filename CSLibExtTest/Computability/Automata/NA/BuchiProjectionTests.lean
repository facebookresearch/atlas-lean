/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.BuchiProjection
public import Cslib.Computability.Languages.OmegaRegularLanguage

/-!
# Tests for the closure of Büchi automata under projection

The projection deletes the last component, not the first: over `A × {0,1}^2` the guessing
automaton reads `(a, x)` as the original reads `(a, x, 0)` or `(a, x, 1)`. The guessing automaton
keeps the states, so ω-regular languages are closed under the projection. On a small automaton
over `Bool × {0,1}^1` whose bit may be `1` only under the letter `true` and must be `1` infinitely
often, the projection accepts the constant word `true` and rejects the constant word `false`.
-/

@[expose] public section

namespace Cslib.BuchiProjectionTests

open Filter Automata Automata.NA Automata.ωAcceptor

/-- The projection deletes the last of two bits. -/
example {A State : Type*} (na : Buchi State (A × (Fin 2 → Bool))) (s t : State) (a : A)
    (x : Bool) :
    ∃ nb : Buchi State (A × (Fin 1 → Bool)),
      nb.Tr s (a, ![x]) t ↔ na.Tr s (a, ![x, false]) t ∨ na.Tr s (a, ![x, true]) t := by
  obtain ⟨nb, -, -, hTr, -⟩ := Buchi.exists_buchi_projection na
  refine ⟨nb, (hTr s (a, ![x]) t).trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a', v⟩, hc, htr⟩
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, hv⟩ := hc
    have hv0 : v 0 = x := congrFun hv 0
    have hv' : v = ![x, v 1] := by
      funext i
      fin_cases i
      · exact hv0
      · rfl
    rcases hb : v 1 with _ | _
    · exact Or.inl (by rwa [hv', hb] at htr)
    · exact Or.inr (by rwa [hv', hb] at htr)
  · rintro (h | h)
    · exact ⟨(a, ![x, false]), Prod.ext rfl (funext fun i => by fin_cases i; rfl), h⟩
    · exact ⟨(a, ![x, true]), Prod.ext rfl (funext fun i => by fin_cases i; rfl), h⟩

/-- The guessing automaton has the states of the original one, so the projection of an ω-regular
language is ω-regular. -/
example {A : Type*} {n : ℕ} {p : ωLanguage (A × (Fin (n + 1) → Bool))} (hp : p.IsRegular) :
    (p.map fun c => (c.1, Fin.init c.2)).IsRegular := by
  obtain ⟨σ, hσ, na, rfl⟩ := hp
  obtain ⟨nb, -, -, -, hnb⟩ := Buchi.exists_buchi_projection na
  exact ⟨σ, hσ, nb, hnb⟩

/-- An automaton over `Bool × {0,1}^1` that remembers the bit it last read, may read the bit `1`
only together with the letter `true`, and accepts when it remembers `1` infinitely often. -/
def bitBelowLetter : Buchi Bool (Bool × (Fin 1 → Bool)) where
  Tr _ c t := t = c.2 0 ∧ (c.2 0 = true → c.1 = true)
  start := Set.univ
  accept := {true}

/-- The constant word over `Bool × {0,1}^0` with letter `a`. -/
def constWord (a : Bool) : ωSequence (Bool × (Fin 0 → Bool)) := ⟨fun _ => (a, Fin.elim0)⟩

/-- The projection accepts the constant word `true`: the guessed bit is `1` throughout. -/
example : ∃ nb : Buchi Bool (Bool × (Fin 0 → Bool)),
    (language nb = (language bitBelowLetter).map fun c => (c.1, Fin.init c.2)) ∧
      constWord true ∈ language nb := by
  obtain ⟨nb, -, -, -, hnb⟩ := Buchi.exists_buchi_projection bitBelowLetter
  refine ⟨nb, hnb, ?_⟩
  rw [hnb]
  refine ⟨⟨fun _ => (true, ![true])⟩, ⟨⟨fun _ => true⟩, ⟨Set.mem_univ _, fun _ => ?_⟩, ?_⟩, ?_⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact Frequently.of_forall fun _ => rfl
  · exact ωSequence.ext fun _ => Prod.ext rfl (funext fun i => i.elim0)

/-- The projection rejects the constant word `false`: under the letter `false` the guessed bit is
`0`, so the automaton remembers `1` at most at the start. -/
example : ∃ nb : Buchi Bool (Bool × (Fin 0 → Bool)),
    (language nb = (language bitBelowLetter).map fun c => (c.1, Fin.init c.2)) ∧
      constWord false ∉ language nb := by
  obtain ⟨nb, -, -, -, hnb⟩ := Buchi.exists_buchi_projection bitBelowLetter
  refine ⟨nb, hnb, ?_⟩
  rw [hnb]
  rintro ⟨xs, ⟨ss, ⟨-, htr⟩, hacc⟩, hxs⟩
  obtain ⟨k, hk, hacc'⟩ := frequently_atTop.mp hacc 1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hss, hbit⟩ := htr j
  have hletter : (xs j).1 = false := congrArg Prod.fst (congrFun (congrArg ωSequence.get hxs) j)
  have hone : (xs j).2 0 = true := hss ▸ hacc'
  exact Bool.false_ne_true (hletter.symm.trans (hbit hone))

end Cslib.BuchiProjectionTests
