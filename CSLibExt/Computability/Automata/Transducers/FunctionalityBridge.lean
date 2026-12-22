/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.FunctionalityCheck

/-! # From letter tables to the pinned word-labelled semantics

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6 and IV.1.
-/

@[expose] public section

namespace Cslib.Automata.LetterTransducer

variable {Q A B : Type*} [Fintype Q] [Fintype A] [Finite B]

/-- The word-labelled presentation of a finite letter table. Each input
label is lifted to its singleton free-monoid word; output words are unchanged.

Derived here to compare the bounded checker with the pinned `WordTransducer`.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.1), and IV.1. -/
def Table.toWordTransducer (T : Table Q A B) : WordTransducer Q A B where
  automaton := {
    toNA := {
      toLTS := ⟨fun p l q => ∃ a, l.1 = FreeMonoid.of a ∧ l.2.toList ∈ T.edge p a q⟩
      start := {T.start} }
    accept := {q | T.final q = true} }
  unique_start := ⟨T.start, rfl, fun _ h => h⟩
  finite_edges := by
    classical
    let f (pa : Q × A × Q) := (T.edge pa.1 pa.2.1 pa.2.2).image fun y =>
      (pa.1, (FreeMonoid.of pa.2.1, FreeMonoid.ofList y), pa.2.2)
    let es := Finset.univ.biUnion f
    apply es.finite_toSet.subset
    rintro ⟨p, ⟨x, y⟩, q⟩ ⟨a, rfl, ha⟩
    exact Finset.mem_biUnion.mpr ⟨(p, a, q), Finset.mem_univ _,
      Finset.mem_image.mpr ⟨y.toList, ha, rfl⟩⟩

private def wordLabel (l : A × List B) : FreeMonoid A × FreeMonoid B :=
  (FreeMonoid.of l.1, FreeMonoid.ofList l.2)

omit [Fintype A] [Finite B] in
private theorem prod_wordLabel (l : List (A × List B)) :
    (l.map wordLabel).prod = (FreeMonoid.ofList (l.map Prod.fst),
      FreeMonoid.ofList (l.flatMap Prod.snd)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [wordLabel, ih, List.flatMap_cons, Prod.mk_mul_mk]

private theorem wordPath_map (T : Table Q A B) {p q : Q} {l : List (A × List B)}
    (h : T.lts.MTr p l q) : T.toWordTransducer.automaton.MTr p (l.map wordLabel) q := by
  induction h with
  | refl => exact .refl
  | stepL h _ ih => exact .stepL ⟨_, rfl, h⟩ ih

private theorem wordPath_preimage (T : Table Q A B) {p q : Q}
    {l : List (FreeMonoid A × FreeMonoid B)} (h : T.toWordTransducer.automaton.MTr p l q) :
    ∃ l', T.lts.MTr p l' q ∧ l'.map wordLabel = l := by
  induction h with
  | refl => exact ⟨[], .refl, rfl⟩
  | @stepL p a r l q htr _ ih =>
    have htr' : ∃ c, a.1 = FreeMonoid.of c ∧ a.2.toList ∈ T.edge p c r := htr
    obtain ⟨c, hc, ho⟩ := htr'
    obtain ⟨l', hl', rfl⟩ := ih
    refine ⟨(c, a.2.toList) :: l', .stepL ho hl', ?_⟩
    have heq : wordLabel (c, a.2.toList) = a := Prod.ext hc.symm rfl
    exact congrArg (· :: l'.map wordLabel) heq

/-- The word-labelled presentation accepts exactly the outputs produced by
the letter table from its initial state to a final state.

Derived here by translating CSLib paths and their label products in both directions.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
III.6, Eq. (6.2), and IV.1. -/
theorem Table.mem_toWordTransducer_realized_iff (T : Table Q A B) (w : List A) (v : List B) :
    FreeMonoid.ofList v ∈ T.toWordTransducer.realized (FreeMonoid.ofList w) ↔
      ∃ q, T.final q = true ∧ T.Produces T.start q w v := by
  rw [WordTransducer.mem_realized_iff]
  constructor
  · rintro ⟨s, hs, q, hq, l, hl, hp⟩
    have hs' : s = T.start := hs
    subst s
    obtain ⟨l', h, rfl⟩ := wordPath_preimage T hl
    rw [prod_wordLabel, Prod.mk.injEq] at hp
    exact ⟨q, hq, l', h, congrArg FreeMonoid.toList hp.1, congrArg FreeMonoid.toList hp.2⟩
  · rintro ⟨q, hq, l, h, rfl, rfl⟩
    exact ⟨T.start, rfl, q, hq, l.map wordLabel, wordPath_map T h, prod_wordLabel l⟩

/-- On a normalized presentation the executable test is correct for the
pinned word-labelled transduction, not just the table's internal entry relation.

Derived here by the label translation and the normalized-table criterion.

Source: Berstel, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>,
IV.1, Proposition 1.1 and Theorem 1.2. -/
theorem Table.checkEntries_iff_realized [DecidableEq Q] [DecidableEq A] [DecidableEq B]
    {T : Table Q A B} (hT : T.Normalized) :
    T.checkEntries = true ↔ ∀ w, (T.toWordTransducer.realized w).Subsingleton := by
  rw [checkEntries_iff_functional hT]
  constructor
  · intro h w u hu v hv
    obtain ⟨q, hq, hp⟩ := (T.mem_toWordTransducer_realized_iff w.toList u.toList).1 hu
    obtain ⟨q', hq', hp'⟩ := (T.mem_toWordTransducer_realized_iff w.toList v.toList).1 hv
    exact FreeMonoid.ext (h _ _ _ _ _ hq hq' hp hp')
  · intro h w u v q q' hq hq' hu hv
    have hu' := (T.mem_toWordTransducer_realized_iff w u).2 ⟨q, hq, hu⟩
    have hv' := (T.mem_toWordTransducer_realized_iff w v).2 ⟨q', hq', hv⟩
    exact congrArg FreeMonoid.toList (h _ hu' hv')

end Cslib.Automata.LetterTransducer
