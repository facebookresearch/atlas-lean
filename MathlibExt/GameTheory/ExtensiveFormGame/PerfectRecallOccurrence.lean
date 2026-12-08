/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.PerfectRecall
public import MathlibExt.GameTheory.ExtensiveFormSubgame

/-!
# Perfect recall on decision occurrences

The own past of player `i` at an occurrence of a finite extensive-form game records the moves of
`i` on the path from the root to it. The decision occurrences of an information set together
with their own pasts are exactly those described by `OccursAfter`. With nonempty action types,
perfect recall, defined through personal traces of terminal histories, therefore says that all
decision occurrences of each information set of `i` have the same own past.

## Main statements

* `ExtensiveFormGame.occursAfter_iff_exists_occurrence`
* `ExtensiveFormGame.perfectRecall_iff_ownPast_eq`
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]

/-- The own past of player `i` at an occurrence: the information sets of `i` on the path from
the root, in order, each with the action chosen there. -/
def ownPast (i : ι) : (t : ExtensiveFormGame ι I A) → t.Occurrence → List (OwnMove A i)
  | .terminal _, _ => []
  | .chance _ _, none => []
  | .chance _ next, some o => ownPast i (next o.1) o.2
  | .decision _ _ _, none => []
  | .decision j h next, some o => ownMove i j h o.1 ++ ownPast i (next o.1) o.2

/-- A decision occurrence of `i` at `h` occurs after its own past. -/
theorem occursAfter_ownPast {i : ι} {h : I i} :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence),
      (t.subtreeAt o).rootLabel = some ⟨i, h⟩ → OccursAfter i h t (t.ownPast i o)
  | .terminal _, _, hr => by simp [subtreeAt, rootLabel] at hr
  | .chance _ _, none, hr => by simp [subtreeAt, rootLabel] at hr
  | .chance _ next, some ⟨a, o⟩, hr => .chance a (occursAfter_ownPast (next a) o hr)
  | .decision j h' next, none, hr => by
    simp only [subtreeAt, rootLabel, Option.some.injEq, Sigma.mk.injEq] at hr
    obtain ⟨rfl, hh⟩ := hr
    cases eq_of_heq hh
    exact .here
  | .decision j h' next, some ⟨a, o⟩, hr => .decision a (occursAfter_ownPast (next a) o hr)

/-- Every own past described by `OccursAfter` is the own past of a decision occurrence. -/
theorem exists_occurrence_of_occursAfter {i : ι} {h : I i} {t : ExtensiveFormGame ι I A}
    {p : List (OwnMove A i)} (ho : OccursAfter i h t p) :
    ∃ o : t.Occurrence, (t.subtreeAt o).rootLabel = some ⟨i, h⟩ ∧ t.ownPast i o = p := by
  induction ho with
  | here => exact ⟨root _, rfl, rfl⟩
  | @chance n law next a p _ ih =>
    obtain ⟨o, h₁, h₂⟩ := ih
    exact ⟨(some ⟨a, o⟩ : Option (Σ a, (next a).Occurrence)), h₁, h₂⟩
  | @decision j h' next a p _ ih =>
    obtain ⟨o, h₁, h₂⟩ := ih
    exact ⟨(some ⟨a, o⟩ : Option (Σ a, (next a).Occurrence)), h₁, by
      change ownMove i j h' a ++ (next a).ownPast i o = _
      rw [h₂]⟩

/-- `OccursAfter` describes exactly the decision occurrences and their own pasts. -/
theorem occursAfter_iff_exists_occurrence {i : ι} {h : I i} {t : ExtensiveFormGame ι I A}
    {p : List (OwnMove A i)} :
    OccursAfter i h t p ↔
      ∃ o : t.Occurrence, (t.subtreeAt o).rootLabel = some ⟨i, h⟩ ∧ t.ownPast i o = p :=
  ⟨exists_occurrence_of_occursAfter, fun ⟨o, hr, hp⟩ => hp ▸ occursAfter_ownPast t o hr⟩

/-- With nonempty action types, perfect recall says that any two decision occurrences of one
information set of `i` have the same own past. -/
theorem perfectRecall_iff_ownPast_eq [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A}
    {i : ι} :
    t.PerfectRecall i ↔
      ∀ (h : I i) (o o' : t.Occurrence), (t.subtreeAt o).rootLabel = some ⟨i, h⟩ →
        (t.subtreeAt o').rootLabel = some ⟨i, h⟩ → t.ownPast i o = t.ownPast i o' := by
  rw [perfectRecall_iff_occursAfter]
  constructor
  · intro hr h o o' ho ho'
    exact hr h _ _ (occursAfter_ownPast t o ho) (occursAfter_ownPast t o' ho')
  · intro hr h p p' ho ho'
    obtain ⟨o, hro, rfl⟩ := exists_occurrence_of_occursAfter ho
    obtain ⟨o', hro', rfl⟩ := exists_occurrence_of_occursAfter ho'
    exact hr h o o' hro hro'

end ExtensiveFormGame

end MathlibExt.GameTheory
