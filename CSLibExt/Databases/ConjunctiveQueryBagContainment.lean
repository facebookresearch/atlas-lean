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

## References

* [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993,
  pp. 59–70 (§2, p. 60, §3.2, pp. 61–62, and §4.2, Proposition 4.4,
  p. 64)][chaudhuri1993optimization]
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Databases.ConjunctiveQueries.BagContainment

/-- **Bag database.** For $n \in \mathbb{N}$, a bag database with values in $\{0, \dots, n\}$
assigns to each fact, a pair of a relation name $p \in \mathbb{N}$ and a finite list of values in
$\{0, \dots, n\}$, a multiplicity in $\mathbb{N}$, with only finitely many facts of nonzero
multiplicity; a fact of multiplicity $0$ is absent.

Source: [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993,
pp. 59–70 (§2, p. 60)][chaudhuri1993optimization], for relations as bags of tuples and databases
that give each relation name a relation; the encoding by relation names and ordered argument lists
over $\{0, \dots, n\}$ is derived here. -/
abbrev BagDB (n : ℕ) := (ℕ × List (Fin (n + 1))) →₀ ℕ

/-- **Body variables of a conjunctive query.** A constant-free conjunctive query $Q$ with variables
in $\mathbb{N}$ is given by a head list of variables and a body list of atoms, each a relation name
in $\mathbb{N}$ with a list of variables. The body variables of $Q$ form the finite set of variables
that occur as arguments of its body atoms.

Source: derived here. -/
def bodyVars (q : CQ) : Finset ℕ := (q.body.flatMap fun a => a.2).toFinset

/-- **Body valuation.** For $n \in \mathbb{N}$ and a constant-free conjunctive query $Q$ with
variables in $\mathbb{N}$, a body valuation of $Q$ with values in $\{0, \dots, n\}$ is a map from
the body variables of $Q$, the variables occurring as arguments of its body atoms, to
$\{0, \dots, n\}$.

Source: derived here. -/
abbrev Valuation (n : ℕ) (q : CQ) := ↥(bodyVars q) → Fin (n + 1)

/-- **Extension of a body valuation.** For $n \in \mathbb{N}$, a constant-free conjunctive query $Q$
with variables in $\mathbb{N}$ and a map $\sigma$ from its body variables (those occurring as
arguments of its body atoms) to $\{0, \dots, n\}$, the extension of $\sigma$ maps each variable
$x \in \mathbb{N}$ to $\sigma(x)$ if $x$ is a body variable of $Q$ and to $0$ otherwise.

Source: derived here. -/
def Valuation.extend {n : ℕ} {q : CQ} (σ : Valuation n q) (x : ℕ) : Fin (n + 1) :=
  if hx : x ∈ bodyVars q then σ ⟨x, hx⟩ else 0

/-- **Bag-semantics multiplicity of an answer.** Let $n \in \mathbb{N}$, let $D$ be a bag database
with values in $\{0, \dots, n\}$, writing $D(p, \bar v)$ for the multiplicity of the fact with
relation name $p$ and argument list $\bar v$, and let $t$ be a finite list of values in
$\{0, \dots, n\}$. Let $Q$ be a constant-free conjunctive query with variables in $\mathbb{N}$, head
list $(x_1, \dots, x_k)$ and body atoms $(p_1, \bar u_1), \dots, (p_m, \bar u_m)$, listed with
repetitions. If every head variable of $Q$ occurs in a body atom, the multiplicity of $t$ in $Q$ on
$D$ is $\sum_{\sigma} \prod_{i=1}^{m} D(p_i, \sigma(\bar u_i))$, the sum over the maps $\sigma$ from
the body variables of $Q$ to $\{0, \dots, n\}$ with $(\sigma(x_1), \dots, \sigma(x_k)) = t$, where
$\sigma(\bar u_i)$ applies $\sigma$ to each entry of $\bar u_i$. A repeated body atom contributes
one factor per occurrence. If some head variable of $Q$ occurs in no body atom, the multiplicity
is $0$ by convention.

Source: [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993,
pp. 59–70 (§3.2, pp. 61–62)][chaudhuri1993optimization], the answer of a query as the bag union,
over its assignment mappings, of the products of the multiplicities of the images of its conjuncts;
the encoding over $\{0, \dots, n\}$ and the value $0$ for a head variable outside the body are
derived here. -/
def answerMultiplicity {n : ℕ} (D : BagDB n) (q : CQ) (t : List (Fin (n + 1))) : ℕ :=
  if q.head.toFinset ⊆ bodyVars q then
    ∑ σ : Valuation n q,
      if q.head.map σ.extend = t then
        ∏ i : Fin q.body.length, D ((q.body.get i).1, (q.body.get i).2.map σ.extend)
      else 0
  else 0

/-- **Onto containment mapping with matched positions.** Let $Q'$ and $Q$ be constant-free
conjunctive queries with variables in $\mathbb{N}$, with body atoms at the positions
$0, \dots, m' - 1$ and $0, \dots, m - 1$, and let $h \colon \mathbb{N} \to \mathbb{N}$ map the
variables of $Q'$ to those of $Q$. The structure holds a map $\pi$ from the body positions of $Q'$
onto those of $Q$, together with the facts that $h$ sends the head list of $Q'$ entry by entry to
the head list of $Q$, that $\pi$ is surjective, and that for each position $i$ of $Q'$ the atom of
$Q$ at $\pi(i)$ has the relation name of the atom of $Q'$ at $i$ and its argument list with $h$
applied to each entry.

Source: [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993,
pp. 59–70 (§4.2, p. 64)][chaudhuri1993optimization], for onto containment mappings; the explicit map
on body positions is derived here. -/
structure OntoOccurrences (Q' Q : CQ) (h : ℕ → ℕ) where
  head_eq : Q'.head.map h = Q.head
  /-- The body position of $Q$ to which each body position of $Q'$ is sent. -/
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

/-- **Onto containment mappings give bag containment.** Let $n \in \mathbb{N}$ and let $Q$ and $Q'$
be constant-free conjunctive queries with variables in $\mathbb{N}$, each range-restricted: every
head variable occurs in a body atom. Suppose that a map $h \colon \mathbb{N} \to \mathbb{N}$ from
the variables of $Q'$ to those of $Q$ sends the head list of $Q'$ entry by entry to that of $Q$, and
that a surjection $\pi$ from the body positions of $Q'$ onto those of $Q$ is such that, for each
position $i$ of $Q'$, the atom of $Q$ at $\pi(i)$ has the relation name of the atom of $Q'$ at $i$
and its argument list with $h$ applied to each entry. Then for every bag database $D$ with values in
$\{0, \dots, n\}$ and every finite list $t$ of values in $\{0, \dots, n\}$, the multiplicity of $t$
in $Q$ on $D$ is at most its multiplicity in $Q'$ on $D$. Here the multiplicity of $t$ in a query is
the sum, over the maps $\sigma$ from its body variables to $\{0, \dots, n\}$ that send its head list
to $t$, of the product over its body positions of the multiplicities in $D$ of the facts that
$\sigma$ makes of its atoms.

Source: [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993,
pp. 59–70 (§4.2, Proposition 4.4, p. 64)][chaudhuri1993optimization], which notes that Ioannidis and
Ramakrishnan found the result independently; the formulation over $\{0, \dots, n\}$ with explicit
maps on body positions is derived here. -/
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
