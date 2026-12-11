/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-! # Cherry picking on finite phylogenetic networks

We represent a simple directed network by its finite set of arcs. The vertices are their
endpoints. A leaf's name is its taxon label; picking a pair splices arcs rather than moving
labels. Contraction identifies the two endpoints, taking the union of their neighborhoods.
-/

@[expose] public section

namespace Phylogenetics.CherryCover

variable {V : Type*} [DecidableEq V]

/-- The children of `u` are the heads of the arcs with tail `u`.
Hypotheses: `G` is a finite set of directed arcs on `V`; `u` is a vertex name.
Sources: van Iersel et al., Adv. Appl. Math. 129 (2021), 102222, p. 4, §2. -/
def children (G : Finset (V × V)) (u : V) : Finset V :=
  (G.filter fun e => e.1 = u).image Prod.snd

/-- The parents of `v` are the tails of the arcs with head `v`.
Hypotheses: `G` is a finite set of directed arcs on `V`; `v` is a vertex name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def parents (G : Finset (V × V)) (v : V) : Finset V :=
  (G.filter fun e => e.2 = v).image Prod.fst

/-- A finite, simple, planted phylogenetic network: its arcs increase in some natural-valued
rank; its root has no parent and one child; every other endpoint is a leaf (one parent and no
children), a tree vertex (one parent and at least two children), or a reticulation (at least two
parents and one child). Leaf names serve as taxon labels.
Hypotheses: `G` is a finite arc set on `V`; `ρ` is the distinguished root name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, pp. 3–4, §2. -/
def IsNetwork (ρ : V) (G : Finset (V × V)) : Prop :=
  (∃ rank : V → ℕ, ∀ e ∈ G, rank e.1 < rank e.2) ∧
  (parents G ρ).card = 0 ∧ (children G ρ).card = 1 ∧
  ∀ v ∈ (G.image Prod.fst ∪ G.image Prod.snd).erase ρ,
    ((parents G v).card = 1 ∧ (children G v).card ≠ 1) ∨
    (2 ≤ (parents G v).card ∧ (children G v).card = 1)

/-- Suppress a vertex of indegree and outdegree one by splicing its parent to its child;
leave the graph unchanged at any other degree pair.
Hypotheses: `G` is a finite arc set; `v` is a vertex name.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 10, §2.2. -/
def suppress (G : Finset (V × V)) (v : V) : Finset (V × V) :=
  if (parents G v).card = 1 ∧ (children G v).card = 1 then
    (G.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪ (parents G v).product (children G v)
  else G

/-- All effective picks, recorded as the two incoming leaf arcs in their picking order. Their
heads must be distinct sinks; either their tails coincide, or the second tail is a parent of
the first and the first tail is a reticulation.
Hypotheses: `G` is a finite arc set of a simple phylogenetic network.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 11, §2.2. -/
def picks (G : Finset (V × V)) : Finset ((V × V) × (V × V)) :=
  let stems := G.filter fun e => (children G e.2).card = 0
  (stems.product stems).filter fun (e, f) => e.2 ≠ f.2 ∧
    (e.1 = f.1 ∨ (2 ≤ (parents G e.1).card ∧ (f.1, e.1) ∈ G))

/-- Apply a pick specified by the incoming leaf arcs: delete the first leaf arc of an ordinary
cherry, or the middle arc of a reticulated cherry, and suppress resulting unary parents.
Hypotheses: the ordered pair `(e, f)` belongs to `picks G` for the picking interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 11, §2.2. -/
def pick (G : Finset (V × V)) (e f : V × V) : Finset (V × V) :=
  if e.1 = f.1 then suppress (G.erase e) e.1
  else suppress (suppress (G.erase (f.1, e.1)) e.1) f.1

/-- Orchardness: finitely many effective ordered picks reduce the network to the single arc
from the root to a leaf. Ineffective pairs can be omitted from any sequence.
Hypotheses: `ρ` is the planted root and the input arc set represents a phylogenetic network.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, Definition 2.16 and the
induction basis of Theorem 4.3. -/
inductive Orchard (ρ : V) : Finset (V × V) → Prop where
  | leaf (x : V) (different : ρ ≠ x) : Orchard ρ {(ρ, x)}
  | step {G : Finset (V × V)} {e f : V × V} (legal : (e, f) ∈ picks G)
      (rest : Orchard ρ (pick G e f)) : Orchard ρ G

/-- Contract the arc `u → v`, using `u` for the new vertex name. Parallel arcs that result
from taking the unions of the parent and child sets are a single arc.
Hypotheses: `u → v` is an internal arc for the network-contraction interpretation.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def contract (G : Finset (V × V)) (u v : V) : Finset (V × V) :=
  let f := fun w => if w = v then u else w
  (G.erase (u, v)).image fun e => (f e.1, f e.2)

/-- A legal contraction with specified endpoints: the arc exists, does not leave the root,
and does not enter a leaf. The output uses the tail's name for the identified vertex.
Hypotheses: `ρ` is the planted root; `G` is a simple phylogenetic network's arc set.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4, §2. -/
def InternalArc (ρ : V) (G : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ G ∧ u ≠ ρ ∧ 0 < (children G v).card

private def binaryExample : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 8), (2, 3), (2, 4), (3, 8), (3, 5),
   (4, 9), (4, 7), (5, 11), (5, 7), (8, 9), (9, 10), (7, 12)}

private def firstContraction := contract binaryExample 2 4
private def secondContraction := contract firstContraction 3 5
private def contractedExample : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (1, 8), (2, 3), (2, 9), (3, 8), (3, 11), (3, 12), (8, 9), (9, 10)}

private theorem not_orchard_of_stuck {ρ : V} {G : Finset (V × V)}
    (hsize : G.card ≠ 1) (hstuck : picks G = ∅) : ¬ Orchard ρ G := by
  intro h
  cases h with
  | leaf => simp at hsize
  | step legal _ => simp [hstuck] at legal

private theorem not_orchard_contracted : ¬ Orchard 0 contractedExample := by
  have hm : picks contractedExample = {((3, 11), (3, 12)), ((3, 12), (3, 11))} := by decide
  have hs : contractedExample.card ≠ 1 := by decide
  intro h
  generalize hG : contractedExample = G at h
  cases h with
  | leaf x _ => simp [hG] at hs
  | @step H e f legal rest =>
    subst H
    rw [hm] at legal
    simp only [Finset.mem_insert, Finset.mem_singleton] at legal
    rcases legal with h | h
    all_goals
      cases h
      exact not_orchard_of_stuck (by decide) (by decide) rest

set_option maxRecDepth 16000 in
/-- A binary orchard network on three leaves admits three internal contractions, through
phylogenetic networks on the same leaves, to a non-orchard network. The last contracted arc
runs from a tree vertex to a reticulation. Thus a binary orchard resolution need not have an
orchard quotient under the published definition of contraction.
Hypotheses: none. The root is `0`, and the taxon labels are the leaf names `10`, `11`, `12`.
Sources: van Iersel et al. (2021), doi:10.1016/j.aam.2021.102222, p. 4 (contractions and
resolutions), Definition 2.16, and Lemma 4.4 (the implication tested). -/
theorem exists_binary_orchard_resolution_of_non_orchard :
    ∃ M N : Finset (ℕ × ℕ), IsNetwork 0 M ∧
      (∀ v ∈ M.image Prod.fst ∪ M.image Prod.snd,
        (parents M v).card + (children M v).card ≤ 3) ∧ Orchard 0 M ∧
      (let P := contract M 2 4; let Q := contract P 3 5
       InternalArc 0 M 2 4 ∧ IsNetwork 0 P ∧ InternalArc 0 P 3 5 ∧ IsNetwork 0 Q ∧
       InternalArc 0 Q 3 7 ∧ 2 ≤ (children Q 3).card ∧ 2 ≤ (parents Q 7).card ∧
       contract Q 3 7 = N ∧ ∀ G ∈ [M, P, Q, N], G.image Prod.snd \ G.image Prod.fst = {10, 11, 12}) ∧
      IsNetwork 0 N ∧ ¬ Orchard 0 N := by
  refine ⟨binaryExample, contractedExample, ?_, ?_, ?_, ?_, ?_, not_orchard_contracted⟩
  · exact ⟨⟨id, by decide⟩, by decide⟩
  · decide
  · apply Orchard.step (e := (7, 12)) (f := (5, 11)) (by decide)
    apply Orchard.step (e := (9, 10)) (f := (4, 12)) (by decide)
    apply Orchard.step (e := (8, 10)) (f := (3, 11)) (by decide)
    apply Orchard.step (e := (2, 11)) (f := (2, 12)) (by decide)
    apply Orchard.step (e := (1, 10)) (f := (1, 12)) (by decide)
    exact Orchard.leaf 12 (by decide)
  · exact ⟨by decide +revert, ⟨⟨id, by decide⟩, by decide⟩, by decide +revert,
      ⟨⟨id, by decide⟩, by decide⟩, by decide +revert, by decide, by decide, by decide, by decide⟩
  · exact ⟨⟨id, by decide⟩, by decide⟩

end Phylogenetics.CherryCover
