/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Transducers.RationalRelation

/-! # Tests for rational relations and word-labelled transducers -/

namespace Cslib.Automata

private abbrev Word := FreeMonoid Bool
private abbrev Label := Word × Word
private abbrev State := Fin 3
private abbrev Edge := State × Label × State

private def a : Label := (1, FreeMonoid.ofList [false, true])
private def b : Label := (FreeMonoid.of true, FreeMonoid.of false)

private def aut : NA.FinAcc State Label where
  Tr s l t := (s, l, t) = (0, a, 1) ∨ (s, l, t) = (1, b, 2)
  start := {0}
  accept := {q | q = 0 ∨ q = 2}

private def T : WordTransducer State Bool Bool where
  automaton := aut
  unique_start := ⟨0, rfl, fun _ h ↦ h⟩
  finite_edges := by
    refine (Set.Finite.insert ((0, a, 1) : Edge)
      (Set.finite_singleton ((1, b, 2) : Edge))).subset ?_
    rintro ⟨s, l, t⟩ (h : (s, l, t) = (0, a, 1) ∨ (s, l, t) = (1, b, 2))
    exact h

-- Each path from the start to a final state is either empty or the two-edge chain.
private theorem accepting_labels {t : State} {ls : List Label} (ht : t ∈ aut.accept)
    (hp : aut.MTr 0 ls t) : ls = [] ∨ ls = [a, b] := by
  rcases ls with _ | ⟨l, ls⟩
  · exact Or.inl rfl
  · obtain ⟨s, h, hp⟩ := LTS.MTr.cons_iff.mp hp
    have h₁ : (0, l, s) = ((0, a, 1) : Edge) := by
      rcases h with h | h
      · exact h
      · exact (by decide : (0 : State) ≠ 1) (congrArg Prod.fst h) |>.elim
    obtain ⟨rfl, rfl⟩ := (Prod.mk.inj h₁).2 |> Prod.mk.inj
    cases ls with
    | nil =>
      have h₁t := LTS.MTr.nil_eq aut.toLTS hp
      subst t
      exact (by decide : ¬ ((1 : State) = 0 ∨ (1 : State) = 2)) ht |>.elim
    | cons l ls =>
      obtain ⟨u, h, hp⟩ := LTS.MTr.cons_iff.mp hp
      have h₂ : (1, l, u) = ((1, b, 2) : Edge) := by
        rcases h with h | h
        · exact (by decide : (1 : State) ≠ 0) (congrArg Prod.fst h) |>.elim
        · exact h
      obtain ⟨rfl, rfl⟩ := (Prod.mk.inj h₂).2 |> Prod.mk.inj
      cases ls with
      | nil => exact Or.inr rfl
      | cons l ls =>
        obtain ⟨v, h, _⟩ := LTS.MTr.cons_iff.mp hp
        rcases h with h | h
        · exact (by decide : (2 : State) ≠ 0) (congrArg Prod.fst h) |>.elim
        · exact (by decide : (2 : State) ≠ 1) (congrArg Prod.fst h) |>.elim

-- The first edge reads nothing and emits two letters; the second appends one more output.
example : FreeMonoid.ofList [false, true, false] ∈ T.realized (FreeMonoid.of true) := by
  apply (T.mem_realized_iff _ _).2
  refine ⟨0, rfl, 2, Or.inr rfl, [a, b], ?_, rfl⟩
  exact LTS.MTr.stepL (Or.inl rfl) (LTS.MTr.single aut.toLTS (Or.inr rfl))

-- Reversing the two output chunks does not give another accepted output.
example : FreeMonoid.ofList [false, false, true] ∉ T.realized (FreeMonoid.of true) := by
  intro h
  obtain ⟨s, hs, t, ht, ls, hp, heq⟩ := (T.mem_realized_iff _ _).1 h
  have hs' : s = 0 := hs
  subst s
  rcases accepting_labels ht hp with rfl | rfl
  · exact (by decide : ([] : List Bool) ≠ [true])
      (congrArg (FreeMonoid.toList ∘ Prod.fst) heq)
  · exact (by decide : [false, true, false] ≠ [false, false, true])
      (congrArg (FreeMonoid.toList ∘ Prod.snd) heq)

-- The start is final, so the empty path consumes and emits the empty word.
example : (1 : Word) ∈ T.realized (1 : Word) :=
  (T.mem_realized_iff _ _).2 ⟨0, rfl, 0, Or.inl rfl, [], .refl, rfl⟩

open scoped Pointwise

-- Multiplying two singleton relations appends their words tape by tape. Iteration admits
-- the empty pair even when neither factor contains it.
private def loopLabel : Set Label := ({a} : Set Label) * {b}

example : loopLabel = {(FreeMonoid.of true, FreeMonoid.ofList [false, true, false])} := by
  rw [loopLabel, Set.singleton_mul_singleton]
  rfl

example : (1 : Label) ∈ Submonoid.closure loopLabel := Submonoid.one_mem _

example : IsRationalRelation (Submonoid.closure (loopLabel ∪ {1}) : Set Label) :=
  (((IsRationalRelation.of_finite (Set.finite_singleton a)).mul
    (IsRationalRelation.of_finite (Set.finite_singleton b))).union
      (IsRationalRelation.of_finite (Set.finite_singleton 1))).star

private def twoOutputs (x : Word) : Set Word :=
  {y | x = 1 ∧ (y = FreeMonoid.of false ∨ y = FreeMonoid.of true)}

-- This transduction has exactly two pairs in its graph.
example : IsRationalTransduction twoOutputs := by
  apply IsRationalTransduction.of_finite_graph
  refine (Set.Finite.insert ((1, FreeMonoid.of false) : Label)
    (Set.finite_singleton ((1, FreeMonoid.of true) : Label))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change x = 1 at hx
  change y = FreeMonoid.of false ∨ y = FreeMonoid.of true at hy
  subst x
  rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

-- The two distinct words in the same output fiber make the rational transduction nonfunctional.
example : ¬ IsRationalFunction twoOutputs := by
  intro h
  have he := h.eq_of_mem (x := 1) (y := FreeMonoid.of false) (z := FreeMonoid.of true)
    ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩
  exact (by decide : [false] ≠ [true]) (congrArg FreeMonoid.toList he)

end Cslib.Automata
