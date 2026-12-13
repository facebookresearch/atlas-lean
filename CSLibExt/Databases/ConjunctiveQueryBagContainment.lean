/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# A sufficient condition for bag containment of conjunctive queries

We reuse the constant-free CQ syntax, but sum natural-number weights on a finite nonempty
value domain. Body positions are distinct even when the atoms at those positions are equal.
This file does not give a converse or an evaluator for arbitrary bag queries.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Databases.ConjunctiveQueries.BagContainment

/-- Finitely supported multiplicities of relational facts with ordered tuples over `Fin (n + 1)`.
The positional encoding is our own. -/
abbrev BagDB (n : ℕ) := (ℕ × List (Fin (n + 1))) →₀ ℕ

/-- The finite set of variables occurring as arguments of relational body atoms. -/
def bodyVars (q : CQ) : Finset ℕ := (q.body.flatMap fun a => a.2).toFinset

/-- A valuation of just the query's relational body variables in `Fin (n + 1)`. -/
abbrev Valuation (n : ℕ) (q : CQ) := ↥(bodyVars q) → Fin (n + 1)

/-- Extend a body valuation to every variable identifier, with value zero outside the body. -/
def Valuation.extend {n : ℕ} {q : CQ} (σ : Valuation n q) (x : ℕ) : Fin (n + 1) :=
  if hx : x ∈ bodyVars q then σ ⟨x, hx⟩ else 0

/-- For a range-restricted query, sum the weights of body valuations giving the ordered head
`t`. The weight multiplies the input multiplicities over all body positions, counting repeats.
For an unsafe head this definition returns zero. -/
def answerMultiplicity {n : ℕ} (D : BagDB n) (q : CQ) (t : List (Fin (n + 1))) : ℕ :=
  if q.head.toFinset ⊆ bodyVars q then
    ∑ σ : Valuation n q,
      if q.head.map σ.extend = t then
        ∏ i : Fin q.body.length, D ((q.body.get i).1, (q.body.get i).2.map σ.extend)
      else 0
  else 0

/-- A variable map preserves the ordered head and comes with a surjection on body positions.
The relation name and the mapped ordered arguments must agree at each matched position. -/
structure OntoOccurrences (Q' Q : CQ) (h : ℕ → ℕ) where
  head_eq : Q'.head.map h = Q.head
  position : Fin Q'.body.length → Fin Q.body.length
  onto : Function.Surjective position
  atom_eq : ∀ i, Q.body.get (position i) = ((Q'.body.get i).1, (Q'.body.get i).2.map h)

private theorem mem_bodyVars_iff {q : CQ} {x : ℕ} :
    x ∈ bodyVars q ↔ ∃ i : Fin q.body.length, x ∈ (q.body.get i).2 := by
  unfold bodyVars
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    refine ⟨i, ?_⟩
    rwa [hi]
  · rintro ⟨i, hi⟩
    exact ⟨q.body.get i, List.get_mem _ _, hi⟩

private def pullVar {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h)
    (x : ↥(bodyVars Q')) : ↥(bodyVars Q) :=
  ⟨h x.val, by
    obtain ⟨i, hi⟩ := mem_bodyVars_iff.mp x.property
    refine mem_bodyVars_iff.mpr ⟨m.position i, ?_⟩
    rw [m.atom_eq i]
    exact List.mem_map.mpr ⟨x.val, hi, rfl⟩⟩

private theorem pullVar_surjective {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h) :
    Function.Surjective (pullVar m) := by
  intro y
  obtain ⟨j, hj⟩ := mem_bodyVars_iff.mp y.property
  obtain ⟨i, hi⟩ := m.onto j
  rw [← hi, m.atom_eq i] at hj
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hj
  exact ⟨⟨x, mem_bodyVars_iff.mpr ⟨i, hx⟩⟩, Subtype.ext hxy⟩

private def pull {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h)
    (σ : Valuation n Q) : Valuation n Q' := σ ∘ pullVar m

private theorem pull_injective {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h) :
    Function.Injective (pull (n := n) m) := by
  intro σ τ he
  funext y
  obtain ⟨x, hx⟩ := pullVar_surjective m y
  rw [← hx]
  exact congrFun he x

private theorem extend_pull {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h)
    (σ : Valuation n Q) (x : ℕ) (hx : x ∈ bodyVars Q') :
    (pull m σ).extend x = σ.extend (h x) := by
  have hh : h x ∈ bodyVars Q := (pullVar m ⟨x, hx⟩).property
  simp only [Valuation.extend, dite_eq_left hx, dite_eq_left hh, pull, Function.comp_apply, pullVar]

private theorem head_pull {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ} (m : OntoOccurrences Q' Q h)
    (hs' : Q'.head.toFinset ⊆ bodyVars Q') (σ : Valuation n Q) :
    Q'.head.map (pull m σ).extend = Q.head.map σ.extend := by
  rw [← m.head_eq, List.map_map]
  exact List.map_congr_left fun x hx => extend_pull m σ x (hs' (List.mem_toFinset.mpr hx))

private def atomWeight {n : ℕ} {q : CQ} (D : BagDB n) (σ : Valuation n q)
    (i : Fin q.body.length) : ℕ := D ((q.body.get i).1, (q.body.get i).2.map σ.extend)

private theorem atomWeight_pull {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ}
    (m : OntoOccurrences Q' Q h) (D : BagDB n) (σ : Valuation n Q) (i : Fin Q'.body.length) :
    atomWeight D (pull m σ) i = atomWeight D σ (m.position i) := by
  have hargs : (Q'.body.get i).2.map (pull m σ).extend =
      ((Q'.body.get i).2.map h).map σ.extend := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx => extend_pull m σ x (mem_bodyVars_iff.mpr ⟨i, hx⟩)
  unfold atomWeight
  rw [m.atom_eq i]
  exact congrArg (fun l => D ((Q'.body.get i).1, l)) hargs

private theorem weight_le {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ}
    (m : OntoOccurrences Q' Q h) (D : BagDB n) (σ : Valuation n Q) :
    (∏ i, atomWeight D σ i) ≤ ∏ j, atomWeight D (pull m σ) j := by
  let f := atomWeight D σ
  let g := atomWeight D (pull m σ)
  have hw (j : Fin Q'.body.length) : g j = f (m.position j) := atomWeight_pull m D σ j
  change (∏ i, f i) ≤ ∏ j, g j
  by_cases hz : (∏ i, f i) = 0
  · simp [hz]
  · let s (i : Fin Q.body.length) : Fin Q'.body.length := Classical.choose (m.onto i)
    have hs (i : Fin Q.body.length) : m.position (s i) = i := Classical.choose_spec (m.onto i)
    have hinj : Function.Injective s := fun i j e =>
      (hs i).symm.trans ((congrArg m.position e).trans (hs j))
    refine Finset.prod_le_prod_of_injOn s hinj.injOn (Finset.subset_univ _) ?_ ?_
    · intro i _
      exact le_of_eq ((hw (s i)).trans (congrArg f (hs i))).symm
    · intro j _ _
      have hn : f (m.position j) ≠ 0 := fun hzero =>
        hz (Finset.prod_eq_zero (Finset.mem_univ _) hzero)
      rw [hw j]
      exact Nat.pos_of_ne_zero hn

/-- For two range-restricted constant-free queries over `Fin (n + 1)`, suppose a variable map
from `Q'` to `Q` preserves the ordered head and sends each body atom of `Q'` to a body atom of
`Q` with the same relation name and mapped arguments, through a surjection on body positions.
Then for every finitely supported bag database and ordered output tuple, the multiplicity for
`Q` is at most that for `Q'`.

Compare Chaudhuri and Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §4.2,
Proposition 4.4, for bags, and Ioannidis and Ramakrishnan, *Containment of Conjunctive Queries:
Beyond Relations as Sets*, ACM TODS 20(3), 1995, Theorem 5.1, p. 310, for the more general
type-B result with its label-monotonicity hypothesis. The formulation over `Fin (n + 1)`
with explicit maps on list positions is derived here. -/
theorem answerMultiplicity_le_of_onto {n : ℕ} {Q Q' : CQ} {h : ℕ → ℕ}
    (hs : Q.head.toFinset ⊆ bodyVars Q) (hs' : Q'.head.toFinset ⊆ bodyVars Q')
    (m : OntoOccurrences Q' Q h) (D : BagDB n) (t : List (Fin (n + 1))) :
    answerMultiplicity D Q t ≤ answerMultiplicity D Q' t := by
  classical
  unfold answerMultiplicity
  rw [ite_eq_left hs, ite_eq_left hs']
  apply Finset.sum_le_sum_of_injOn (pull m) (pull_injective m).injOn (Finset.subset_univ _)
  · intro σ _
    rw [head_pull m hs' σ]
    by_cases ht : Q.head.map σ.extend = t
    · simpa only [ite_eq_left ht, atomWeight] using weight_le m D σ
    · simp [ht]
  · intro _ _ _
    exact Nat.zero_le _

end Cslib.Databases.ConjunctiveQueries.BagContainment
