/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.CombinatorialSubstitution
import Mathlib.Data.Fin.VecNotation

/-! # Tests for combinatorial substitutions

The general construction in dimension zero, which the stated definition does not cover, and two
substitutions from Examples 2.4 and 2.5 of Jolivet and Kari: an inconsistent one and an
overlapping one, both domino substitutions, the second domino-to-domino.
-/

open Cslib.CombinatorialSubstitutionWanted

namespace CSLibExtTest.TheoryOfComputation.CombinatorialSubstitution

/-! ### Dimension zero -/

/-- In dimension zero every substitution is consistent: all vectors are equal. -/
example {A : Type} (σ : Substitution 0 A) : σ.semantics.consistent := by
  refine σ.semantics.consistent_spec.mpr fun P hP => (σ.semantics.consistentOn_spec P).mpr ⟨hP, ?_⟩
  intro c _ c' _ γ δ hγ hδ
  obtain ⟨v, hv⟩ := σ.semantics.imageVector_defined γ hγ.1
  obtain ⟨w, hw⟩ := σ.semantics.imageVector_defined δ hδ.1
  rw [hv, hw, Subsingleton.elim v w]

/-- In dimension zero every substitution is non-overlapping: a pattern has at most one cell. -/
example {A : Type} (σ : Substitution 0 A) : σ.semantics.nonOverlapping := by
  refine σ.semantics.nonOverlapping_spec.mpr fun P hP =>
    (σ.semantics.nonOverlappingOn_spec P).mpr ⟨hP, ?_⟩
  intro c hc c' hc' hne
  exact (hne (P.distinct hc hc' (Subsingleton.elim _ _))).elim

/-! ### Checking paths by computation -/

section Decide

variable {d : ℕ} {A : Type} {σ : Substitution d A} {L : List (Rule d A)}

-- Two cells have a rule vector exactly when a rule of the list matches them.
private theorem exists_ruleVector_iff (hσ : σ.rules = {r | r ∈ L}) (c c' : Cell d A) :
    (∃ w, RuleVector σ c c' w) ↔ ∃ r ∈ L,
      (r.source = c.2 ∧ r.target = c'.2 ∧ r.input = c'.1 - c.1) ∨
        (r.source = c'.2 ∧ r.target = c.2 ∧ r.input = c.1 - c'.1) := by
  simp only [RuleVector, hσ, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨r, hr, h1, h2, h3, -⟩ | ⟨r, hr, h1, h2, h3, -⟩⟩
    · exact ⟨r, hr, Or.inl ⟨h1, h2, h3⟩⟩
    · exact ⟨r, hr, Or.inr ⟨h1, h2, h3⟩⟩
  · rintro ⟨r, hr, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact ⟨r.output, Or.inl ⟨r, hr, h1, h2, h3, rfl⟩⟩
    · exact ⟨-r.output, Or.inr ⟨r, hr, h1, h2, h3, rfl⟩⟩

-- A list of cells of a pattern listed by `cells` joins `c` to `c'` when a computable check passes.
private theorem joins_of_check (S : Semantics σ) (hσ : σ.rules = {r | r ∈ L})
    {P : Pattern d A} {cells : List (Cell d A)} (hP : P.cells = {c | c ∈ cells})
    (γ : List (Cell d A)) (c c' : Cell d A)
    (h : γ ≠ [] ∧ (∀ x ∈ γ, ∀ y ∈ γ, x.1 = y.1 → x = y) ∧
      (∀ e ∈ γ.zip γ.tail, ∃ r ∈ L,
        (r.source = e.1.2 ∧ r.target = e.2.2 ∧ r.input = e.2.1 - e.1.1) ∨
          (r.source = e.2.2 ∧ r.target = e.1.2 ∧ r.input = e.1.1 - e.2.1)) ∧
      γ.head? = some c ∧ γ.getLast? = some c' ∧ ∀ x ∈ γ, x ∈ cells) :
    Joins S.isPath P γ c c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨(S.isPath_iff γ).mpr ⟨h1, h2, fun e he => (exists_ruleVector_iff hσ _ _).mpr
    (h3 e he)⟩, h4, h5, fun x hx => ?_⟩
  rw [hP]
  exact h6 x hx

-- The rule vector of two cells, from a matching rule of the list.
private theorem ruleVector_eq_of_mem (S : Semantics σ) (hσ : σ.rules = {r | r ∈ L})
    {c c' : Cell d A} {v : Vector d}
    (h : ∃ r ∈ L, (r.source = c.2 ∧ r.target = c'.2 ∧ r.input = c'.1 - c.1 ∧ v = r.output) ∨
      (r.source = c'.2 ∧ r.target = c.2 ∧ r.input = c.1 - c'.1 ∧ v = -r.output)) :
    S.ruleVector c c' = some v := by
  refine (S.ruleVector_spec c c' v).mpr ?_
  obtain ⟨r, hr, h | h⟩ := h
  · exact Or.inl ⟨r, by rw [hσ]; exact hr, h⟩
  · exact Or.inr ⟨r, by rw [hσ]; exact hr, h⟩

end Decide

/-! ### Two substitutions of the plane -/

-- A vector of the plane.
private abbrev pt (a b : ℤ) : Vector 2 := ![a, b]

-- The pattern of one cell of type `t` at the origin.
private def atOrigin (t : Bool) : Pattern 2 Bool :=
  ⟨{(0, t)}, Set.finite_singleton _, Set.injOn_singleton _ _⟩

-- Two cells at distinct positions form a pattern.
private theorem injOn_pair_of_ne {a b : Cell 2 Bool} (h : a.1 ≠ b.1) :
    Set.InjOn Prod.fst ({a, b} : Set (Cell 2 Bool)) := by
  rintro x (rfl | rfl) y (rfl | rfl) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

-- A substitution on the alphabet `Bool` with single-cell base patterns and listed rules.
private def ofRules (L : List (Rule 2 Bool)) (h0 : ∀ r ∈ L, (0 : Vector 2) ≠ r.input)
    (hdet : ∀ r ∈ L, ∀ s ∈ L,
      r.source = s.source → r.target = s.target → r.input = s.input → r.output = s.output)
    (hrev : ∀ r ∈ L, ∀ s ∈ L,
      ¬(s.source = r.target ∧ s.target = r.source ∧ s.input = -r.input)) :
    Substitution 2 Bool where
  base := atOrigin
  rules := {r | r ∈ L}
  finite := L.finite_toSet
  startingDistinct r hr := injOn_pair_of_ne (h0 r hr)
  deterministic := hdet
  noReverse := hrev

/-! #### Example 2.4: an inconsistent substitution

The source's types 1 and 2 are `true` and `false`. -/

private def rules24 : List (Rule 2 Bool) :=
  [⟨true, true, pt 1 0, pt 1 0⟩, ⟨false, true, pt 0 1, pt 0 1⟩, ⟨false, false, pt 1 0, pt 1 (-1)⟩]

private def ex24 : Substitution 2 Bool := ofRules rules24 (by decide) (by decide) (by decide)

-- The four cells of a loop of starting patterns, in their order along it.
private def cells24 : List (Cell 2 Bool) :=
  [(pt 0 0, false), (pt 1 0, false), (pt 1 1, true), (pt 0 1, true)]

private def P24 : Pattern 2 Bool where
  cells := {c | c ∈ cells24}
  finite := cells24.finite_toSet
  distinct := by
    show ∀ a ∈ cells24, ∀ b ∈ cells24, a.1 = b.1 → a = b
    decide

-- The stretch of `cyc` from its first cell `x` to the next cell `y`.
private def path (cyc : List (Cell 2 Bool)) (x y : Cell 2 Bool) : List (Cell 2 Bool) :=
  let l := cyc.dropWhile (· ≠ x)
  l.take (l.idxOf y + 1)

private theorem covered24 (S : Semantics ex24) : S.covered P24 := by
  have key : ∀ c ∈ cells24, ∀ c' ∈ cells24,
      let γ := path (cells24 ++ cells24) c c'
      γ ≠ [] ∧ (∀ x ∈ γ, ∀ y ∈ γ, x.1 = y.1 → x = y) ∧
        (∀ e ∈ γ.zip γ.tail, ∃ r ∈ rules24,
          (r.source = e.1.2 ∧ r.target = e.2.2 ∧ r.input = e.2.1 - e.1.1) ∨
            (r.source = e.2.2 ∧ r.target = e.1.2 ∧ r.input = e.1.1 - e.2.1)) ∧
        γ.head? = some c ∧ γ.getLast? = some c' ∧ ∀ x ∈ γ, x ∈ cells24 := by
    decide
  exact (S.covered_spec P24).mpr fun c hc c' hc' =>
    ⟨path (cells24 ++ cells24) c c', joins_of_check S rfl rfl _ c c' (key c hc c' hc')⟩

/-- The source's Example 2.4 is a domino substitution that is not consistent: around the loop of
its four cells the image vector is $(0, -1)$, not $0$. -/
example : ¬(combinatorialSubstitution 2 (by decide) Bool ex24).consistent := by
  set S := combinatorialSubstitution 2 (by decide) Bool ex24
  intro h
  have hmem : (pt 0 0, false) ∈ P24.cells := List.mem_cons_self
  have hloop := ((S.consistentOn_spec P24).mp (S.consistent_spec.mp h P24 (covered24 S))).2 _ hmem _
    hmem (cells24 ++ [(pt 0 0, false)]) [(pt 0 0, false)]
    (joins_of_check S rfl rfl _ _ _ (by decide)) (joins_of_check S rfl rfl _ _ _ (by decide))
  have h1 : S.ruleVector (pt 0 0, false) (pt 1 0, false) = some (pt 1 (-1)) :=
    ruleVector_eq_of_mem S rfl (by decide)
  have h2 : S.ruleVector (pt 1 0, false) (pt 1 1, true) = some (pt 0 1) :=
    ruleVector_eq_of_mem S rfl (by decide)
  have h3 : S.ruleVector (pt 1 1, true) (pt 0 1, true) = some (-pt 1 0) :=
    ruleVector_eq_of_mem S rfl (by decide)
  have h4 : S.ruleVector (pt 0 1, true) (pt 0 0, false) = some (-pt 0 1) :=
    ruleVector_eq_of_mem S rfl (by decide)
  simp only [S.imageVector_spec, cells24, List.cons_append, List.nil_append, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, h1, h2, h3, h4,
    Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at hloop
  revert hloop
  decide

example : ex24.semantics.domino ∧ ¬ex24.semantics.dominoToDomino := by
  rw [ex24.semantics.dominoToDomino_spec, ex24.semantics.domino_spec]
  have hin : ∀ r ∈ rules24, UnitOffset r.input := by
    unfold UnitOffset
    decide
  refine ⟨⟨rfl, hin⟩, fun h => ?_⟩
  have hout : ¬UnitOffset (pt 1 (-1)) := by
    unfold UnitOffset
    decide
  exact hout (h.2 ⟨false, false, pt 1 0, pt 1 (-1)⟩
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1

/-! #### Example 2.5: an overlapping substitution -/

private def rules25 : List (Rule 2 Bool) :=
  [⟨true, true, pt 1 0, pt 1 0⟩, ⟨true, true, pt 0 1, pt 1 0⟩]

private def ex25 : Substitution 2 Bool := ofRules rules25 (by decide) (by decide) (by decide)

private def cells25 : List (Cell 2 Bool) := [(pt 0 0, true), (pt 1 0, true), (pt 0 1, true)]

private def P25 : Pattern 2 Bool where
  cells := {c | c ∈ cells25}
  finite := cells25.finite_toSet
  distinct := by
    show ∀ a ∈ cells25, ∀ b ∈ cells25, a.1 = b.1 → a = b
    decide

-- The three cells around the origin, visited back and forth.
private def walk25 : List (Cell 2 Bool) :=
  [(pt 1 0, true), (pt 0 0, true), (pt 0 1, true), (pt 0 0, true), (pt 1 0, true)]

private theorem covered25 (S : Semantics ex25) : S.covered P25 := by
  have key : ∀ c ∈ cells25, ∀ c' ∈ cells25,
      let γ := path walk25 c c'
      γ ≠ [] ∧ (∀ x ∈ γ, ∀ y ∈ γ, x.1 = y.1 → x = y) ∧
        (∀ e ∈ γ.zip γ.tail, ∃ r ∈ rules25,
          (r.source = e.1.2 ∧ r.target = e.2.2 ∧ r.input = e.2.1 - e.1.1) ∨
            (r.source = e.2.2 ∧ r.target = e.1.2 ∧ r.input = e.1.1 - e.2.1)) ∧
        γ.head? = some c ∧ γ.getLast? = some c' ∧ ∀ x ∈ γ, x ∈ cells25 := by
    decide
  exact (S.covered_spec P25).mpr fun c hc c' hc' =>
    ⟨path walk25 c c', joins_of_check S rfl rfl _ c c' (key c hc c' hc')⟩

/-- The source's Example 2.5 is overlapping: along the path from the cell at $(0, 1)$ through the
origin to the cell at $(1, 0)$ the image vector is $0$, so their single-cell images coincide. -/
example : ¬(combinatorialSubstitution 2 (by decide) Bool ex25).nonOverlapping := by
  set S := combinatorialSubstitution 2 (by decide) Bool ex25
  intro h
  have hc : (pt 0 1, true) ∈ P25.cells := by
    show _ ∈ cells25
    decide
  have hc' : (pt 1 0, true) ∈ P25.cells := by
    show _ ∈ cells25
    decide
  have h1 : S.ruleVector (pt 0 1, true) (pt 0 0, true) = some (-pt 1 0) :=
    ruleVector_eq_of_mem S rfl (by decide)
  have h2 : S.ruleVector (pt 0 0, true) (pt 1 0, true) = some (pt 1 0) :=
    ruleVector_eq_of_mem S rfl (by decide)
  have himage : S.imageVector [(pt 0 1, true), (pt 0 0, true), (pt 1 0, true)] = some 0 := by
    simp only [S.imageVector_spec, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.foldlM_cons, List.foldlM_nil, h1, h2, Option.map_some, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.some.injEq]
    decide
  have hdisj := ((S.nonOverlappingOn_spec P25).mp (S.nonOverlapping_spec.mp h P25 (covered25 S))).2
    _ hc _ hc' (by decide) _ (joins_of_check S rfl rfl _ _ _ (by decide)) 0 himage
  rw [S.baseOnCell_spec, S.baseOnCell_spec] at hdisj
  have h0 : (0 : Vector 2) ∈ support (ex25.base true) := ⟨(0, true), rfl, rfl⟩
  exact Set.disjoint_left.mp hdisj h0 ⟨0, h0, by decide⟩

example : ex25.semantics.dominoToDomino := by
  rw [ex25.semantics.dominoToDomino_spec, ex25.semantics.domino_spec]
  have hin : ∀ r ∈ rules25, UnitOffset r.input := by
    unfold UnitOffset
    decide
  have hout : ∀ r ∈ rules25, UnitOffset r.output := by
    unfold UnitOffset
    decide
  exact ⟨⟨rfl, hin⟩, fun r hr => ⟨hout r hr, ⟨r.source, rfl⟩, ⟨r.target, rfl⟩⟩⟩

end CSLibExtTest.TheoryOfComputation.CombinatorialSubstitution
