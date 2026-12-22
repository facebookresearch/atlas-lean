/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity

/-!
# Annotated histories in DTLI reconciliation

The objects scored here are annotated histories, not traceback algorithms. A divergence labels
an internal gene vertex; a loss has both a gene edge and a species label. In particular, loss
is not a fifth possible label at an internal vertex. The species-leaf clause of the vertical
inheritance rule matters when two genes are sampled from the same species.

Sources: M. Stolzer, H. Lai, M. Xu, D. Sathaye, B. Vernot and D. Durand,
“Inferring duplications, losses, transfers and incomplete lineage sorting with nonbinary
species trees”, Bioinformatics 28 (2012), i409–i415, §§1.3–2.3,
<https://doi.org/10.1093/bioinformatics/bts386>.
-/

@[expose] public section

namespace Phylogenetics.DTLI

open Finset Relation

/-- A gene divergence is labeled as duplication, transfer, speciation, or deep coalescence.
Sources: Stolzer et al. (2012), §2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
inductive Event where
  | duplication | transfer | speciation | deepCoalescence
  deriving DecidableEq

/-- The input consists of two finite rooted trees with arcs directed from parent to child.
Every internal gene vertex has exactly two distinct children; a species vertex may have any
number of children other than one. Each gene leaf is assigned to a species leaf.
Sources: Stolzer et al. (2012), §§1.3–2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
structure Input (G S : Type*) where
  geneFinite : Finite G
  speciesFinite : Finite S
  /-- The gene and species parent-to-child graphs. -/
  gene : Digraph G
  /-- The species graph, not required to be binary. -/
  species : Digraph S
  geneRoot : G
  speciesRoot : S
  geneTree : gene.IsRootedTree geneRoot
  speciesTree : species.IsRootedTree speciesRoot
  binary : ∀ g, (∃ c, gene.Adj g c) → ∃ a b, a ≠ b ∧ ∀ c, gene.Adj g c ↔ c = a ∨ c = b
  branching : ∀ s, (∃ t, species.Adj s t) → ∃ a b, a ≠ b ∧ species.Adj s a ∧ species.Adj s b
  sample : {g // ∀ c, ¬gene.Adj g c} → {s // ∀ t, ¬species.Adj s t}

variable {G S : Type*} {I : Input G S}

/-- An annotation of a DTLI input assigns a species to each gene vertex, extending the sampled
leaf map; a divergence label to each internal gene vertex; and a set of species-labeled losses
on each incoming gene edge, indexed by its nonroot child. This is the data of a history, before
checking the event constraints, computing its score, or testing temporal feasibility.
Sources: Stolzer et al. (2012), §2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
structure History (I : Input G S) where
  location : G → S
  sample_eq : ∀ l, location l.val = (I.sample l).val
  event : {g // ∃ c, I.gene.Adj g c} → Event
  losses : {g // g ≠ I.geneRoot} → Finset S

namespace History

variable (R : History I)

/-- A directed gene edge `u → v` is a transfer edge if `u` is labeled transfer and neither
endpoint's species is an ancestor-or-self of the other. The ordered pair of mapped species is
the donor and recipient, in that order.
Sources: Stolzer et al. (2012), §2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def TransferEdge (u v : G) : Prop :=
  ∃ h : I.gene.Adj u v, R.event ⟨u, v, h⟩ = .transfer ∧
    ¬ReflTransGen I.species.Adj (R.location u) (R.location v) ∧
    ¬ReflTransGen I.species.Adj (R.location v) (R.location u)

open Classical in
/-- For a daughter gene `c` of `p`, its inherited species set at `p` is `{M(c)}` if `M(p)`
is a species leaf. Otherwise it consists of children of `M(p)` ancestral to the species of a
gene leaf reachable from `c` by a path containing no transfer edge (including a path of length
zero). The formula also defines a set for arbitrary `p,c`; only gene arcs are used in the test.
Sources: Stolzer et al. (2012), §2.1, Eq. (3),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
noncomputable def inherited [Fintype S] (p c : G) : Finset S :=
  if ∀ s, ¬I.species.Adj (R.location p) s then {R.location c}
  else univ.filter fun s => I.species.Adj (R.location p) s ∧
    ∃ l, (∀ d, ¬I.gene.Adj l d) ∧
      ReflTransGen (fun u v => I.gene.Adj u v ∧ ¬R.TransferEdge u v) c l ∧
      ReflTransGen I.species.Adj s (R.location l)

/-- The duplication test on an annotated binary gene tree requires, for every pair of distinct
children of a vertex, that the vertex is labeled duplication exactly when the two inherited
species sets intersect. Overlap is computed from the mapped leaves and vertical paths.
Sources: Stolzer et al. (2012), §2.1, Eqs. (2)–(3),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def SatisfiesDuplicationTest [Fintype S] : Prop :=
  ∀ p a b (ha : I.gene.Adj p a), I.gene.Adj p b → a ≠ b →
    (R.event ⟨p, a, ha⟩ = .duplication ↔ ∃ s, s ∈ R.inherited p a ∧ s ∈ R.inherited p b)

/-- A legal local event for two daughter genes, as tested by `costCalc`: on the vertical
alternative the parent maps to the least common ancestor of the daughter species. Overlap gives
duplication; without overlap, incomparable daughter species give speciation and comparable
ones give deep coalescence. The transfer alternatives put the parent in either daughter's
species, when the daughters' species are incomparable or equal with disjoint retained sets.
Sources: Stolzer et al. (2012), §2.1, Algorithm 2.1.1, lines 11–21,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def TableEvent [Fintype S] (p a b : G) (e : Event) : Prop :=
  let below := ReflTransGen I.species.Adj
  let s := R.location p
  let l := R.location a
  let r := R.location b
  let apart := ¬below l r ∧ ¬below r l
  let overlap := ∃ t, t ∈ R.inherited p a ∧ t ∈ R.inherited p b
  (below s l ∧ below s r ∧ (∀ t, below t l → below t r → below t s) ∧
    ((overlap ∧ e = .duplication) ∨
     (¬overlap ∧ ((apart ∧ e = .speciation) ∨ (¬apart ∧ e = .deepCoalescence))))) ∨
    (e = .transfer ∧ (s = l ∨ s = r) ∧
      (apart ∨ (l = r ∧ Disjoint (R.inherited a a) (R.inherited b b))))

open Classical in
/-- At an internal gene split with daughter genes `a,b`, the arity-based DTLI model permits a
vertical event at the least common ancestor of their mapped species. Overlapping inherited
sets require duplication. With disjoint sets, co-divergence at a binary species node is
speciation and co-divergence at a polytomy is deep coalescence. Alternatively, with disjoint
sets, a transfer keeps one daughter in the parent's species and sends the other to an
incomparable species. This is the biological event convention; `TableEvent` separately gives
the candidate labels in the pseudocode without identifying the two predicates.
Sources: Stolzer et al. (2012), §§2–2.1, Eqs. (2)–(3),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def LocalEvent [Fintype S] (p a b : G) (e : Event) : Prop :=
  let below := ReflTransGen I.species.Adj
  let s := R.location p
  let l := R.location a
  let r := R.location b
  let arity := (univ.filter (I.species.Adj s)).card
  let overlap := ∃ t, t ∈ R.inherited p a ∧ t ∈ R.inherited p b
  (below s l ∧ below s r ∧ (∀ t, below t l → below t r → below t s) ∧
    ((overlap ∧ e = .duplication) ∨
     (¬overlap ∧ ((arity = 2 ∧ e = .speciation) ∨ (2 < arity ∧ e = .deepCoalescence))))) ∨
    (e = .transfer ∧ ¬overlap ∧ (s = l ∨ s = r) ∧ ¬below l r ∧ ¬below r l)

/-- For an edge `p → c`, the species labels inferred lost are the unoccupied children of `M(c)`
when the location changes, the off-path children of strictly intermediate species on vertical
descent, and, at a duplication, the lineages retained by the parent but not by this child.
On a transfer between incomparable species there are no vertical intermediates between them.
This is the edge loss-placement rule, not a claim that it minimizes losses over refinements.
Sources: Stolzer et al. (2012), §2.1, Eq. (5), and supplementary traceback, `inferLosses`,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def LossOn [Fintype S] (p c : G) (edge : I.gene.Adj p c) (s : S) : Prop :=
  (R.location c ≠ R.location p ∧ I.species.Adj (R.location c) s ∧ s ∉ R.inherited c c) ∨
    (∃ t, TransGen I.species.Adj (R.location p) t ∧ TransGen I.species.Adj t (R.location c) ∧
      I.species.Adj t s ∧ ¬ReflTransGen I.species.Adj s (R.location c)) ∨
    (R.event ⟨p, c, edge⟩ = .duplication ∧ s ∈ R.inherited p p ∧ s ∉ R.inherited p c)

/-- For a given set of permitted labels, these are the histories of the restricted biological
model: they obey `LocalEvent` at every binary gene fork and carry exactly the inferred losses
on every incoming edge. They need not be minimal or temporally feasible. This is not the set
enumerated by Algorithm 2.1.1: `TableEvent` also allows a transfer with the same mapped species
and disjoint retained sets, whereas `LocalEvent` requires incomparable species for a transfer.
Sources: Stolzer et al. (2012), §§2–2.1, Eqs. (2)–(3) and supplementary traceback; compare
Algorithm 2.1.1, line 17,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def candidates (I : Input G S) [Fintype S] (allowed : Set Event) : Set (History I) :=
  {R | (∀ p a b (ha : I.gene.Adj p a), I.gene.Adj p b → a ≠ b →
      R.event ⟨p, a, ha⟩ ∈ allowed ∧ R.LocalEvent p a b (R.event ⟨p, a, ha⟩)) ∧
    ∀ (c : {v // v ≠ I.geneRoot}) p (edge : I.gene.Adj p c.val) s,
      s ∈ R.losses c ↔ R.LossOn p c.val edge s}

/-- Every candidate history, for any set of permitted events, satisfies the source's
both-directions duplication test at every pair of distinct gene children.
Sources: Derived here from Stolzer et al. (2012), §2.1, Eq. (2),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem duplicationTest_of_mem_candidates [Fintype S] {allowed : Set Event}
    (h : R ∈ candidates I allowed) : R.SatisfiesDuplicationTest := by
  intro p a b ha hb hab
  obtain ⟨_, localRule⟩ := h.1 p a b ha hb hab
  rcases localRule with ⟨_, _, _, ⟨overlap, he⟩ | ⟨noOverlap, hco⟩⟩ | ⟨he, noOverlap, _⟩
  · exact ⟨fun _ => overlap, fun _ => he⟩
  · rcases hco with ⟨_, he⟩ | ⟨_, he⟩ <;> simp [he, noOverlap]
  · simp [he, noOverlap]

/-- If the annotation satisfies the duplication test, the parent is mapped to a species leaf,
and two distinct daughters have the same mapped species, the parent is a duplication.
Sources: Derived here from Stolzer et al. (2012), §2.1, Eqs. (2)–(3),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem duplication_of_speciesLeaf [Fintype S] (ok : R.SatisfiesDuplicationTest) {p a b : G}
    (ha : I.gene.Adj p a) (hb : I.gene.Adj p b) (hne : a ≠ b)
    (leaf : ∀ s, ¬I.species.Adj (R.location p) s) (same : R.location a = R.location b) :
    R.event ⟨p, a, ha⟩ = .duplication := by
  classical
  apply (ok p a b ha hb hne).2
  exact ⟨R.location a, by simp [inherited, leaf], by simp [inherited, leaf, same]⟩

open Classical in
/-- For a history and one of the four divergence labels, count one per internal gene vertex
carrying that label. Leaves and edge losses make no contribution.
Sources: Stolzer et al. (2012), §2.1, Eq. (1),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
noncomputable def eventCount [Fintype G] (e : Event) : ℕ :=
  ∑ g : {g // ∃ c, I.gene.Adj g c}, if R.event g = e then 1 else 0

open Classical in
/-- For any annotation the four divergence counts add to the number of internal gene vertices,
including zero when the gene tree is a single leaf.
Sources: Derived here from Stolzer et al. (2012), §2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem eventCount_partition [Fintype G] : R.eventCount .duplication + R.eventCount .transfer +
    R.eventCount .speciation + R.eventCount .deepCoalescence =
      Fintype.card {g // ∃ c, I.gene.Adj g c} := by
  classical
  simp only [eventCount, ← sum_add_distrib, Fintype.card_eq_sum_ones]
  apply sum_congr rfl
  intro g _
  cases R.event g <;> simp

open Classical in
/-- The loss count is the sum over nonroot gene vertices of the numbers of species labels on
their incoming edges. The same species on two different edges counts twice.
Sources: Stolzer et al. (2012), §2.1, Eqs. (1), (5),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
noncomputable def lossCount [Fintype G] : ℕ := ∑ g, (R.losses g).card

open Classical in
/-- For any annotation, the sum of its edge loss counts equals the number of pairs consisting
of a nonroot gene vertex and one of the species labels on its incoming edge.
Sources: Derived here from Stolzer et al. (2012), §2.1,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem lossCount_eq_card_incidents [Fintype G] : R.lossCount = (univ.sigma R.losses).card := by
  simp [lossCount]

/-- In the timing digraph the active species are transfer donors, recipients, and their parents:
constraint 2 uses the parents as vertices even if they never take part in a transfer. Every
proper ancestor precedes each of its active descendants when both species are active. Parents
of either endpoint of an ancestral transfer precede either endpoint of the later transfer
(including the transfer itself). An active proper ancestor of one transfer partner also precedes
the other partner. All other species are isolated.
Sources: Stolzer et al. (2012), §2.2, constraints 1–3; the vertex set here explicitly includes
the parents named by constraint 2,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def timingGraph : Digraph S :=
  let endpoint := fun (g h : G) (s : S) => s = R.location g ∨ s = R.location h
  let participant := fun s => ∃ g h, R.TransferEdge g h ∧ endpoint g h s
  let active := fun s => participant s ∨ ∃ t, participant t ∧ I.species.Adj s t
  ⟨fun x y => (active x ∧ active y ∧ TransGen I.species.Adj x y) ∨
    (∃ g h g' h', R.TransferEdge g h ∧ R.TransferEdge g' h' ∧
      ReflTransGen I.gene.Adj g g' ∧ (I.species.Adj x (R.location g) ∨
      I.species.Adj x (R.location h)) ∧ endpoint g' h' y) ∨
    (active x ∧ ∃ g h, R.TransferEdge g h ∧
      ((TransGen I.species.Adj x (R.location g) ∧ y = R.location h) ∨
      (TransGen I.species.Adj x (R.location h) ∧ y = R.location g)))⟩

/-- For a history on a finite species tree, a temporal ordering is a bijection of species to
positions that puts the source of every strict timing constraint before its target. Such an
ordering exists exactly when the history's timing digraph has no directed cycle.
Sources: Stolzer et al. (2012), §2.2,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem exists_timingOrder_iff [Fintype S] :
    (∃ σ : S ≃ Fin (Fintype.card S), R.timingGraph.IsTopologicalOrder σ) ↔
      R.timingGraph.IsAcyclic := Digraph.isAcyclic_iff_exists_isTopologicalOrder.symm

/-- If there are no transfer edges anywhere in a history, its timing digraph admits a temporal
ordering, even if its species tree has polytomies.
Sources: Derived here from Stolzer et al. (2012), §2.2,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem exists_timingOrder_of_noTransfer [Fintype S] (h : ∀ g c, ¬R.TransferEdge g c) :
    ∃ σ : S ≃ Fin (Fintype.card S), R.timingGraph.IsTopologicalOrder σ := by
  refine ⟨Fintype.equivFin S, ?_⟩
  intro x y hxy
  simp [timingGraph, h] at hxy

/-- For real duplication, loss and transfer weights, a history's score is the sum of each
weight times its event count; speciation and deep coalescence have zero weight. The formula
extends to arbitrary weights; parsimony normally uses positive weights.
Sources: Stolzer et al. (2012), §2.1, Eq. (1),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
noncomputable def cost [Fintype G] (δ κ τ : ℝ) : ℝ :=
  δ * R.eventCount .duplication + κ * R.lossCount + τ * R.eventCount .transfer

/-- For strictly positive real duplication, loss and transfer weights, a history has score zero
exactly when it contains no duplications, no losses and no transfers. Either free divergence
label is unrestricted.
Sources: Derived here from Stolzer et al. (2012), §2.1, Eq. (1),
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem cost_eq_zero_iff [Fintype G] {δ κ τ : ℝ} (hd : 0 < δ) (hl : 0 < κ) (ht : 0 < τ) :
    R.cost δ κ τ = 0 ↔
      R.eventCount .duplication = 0 ∧ R.lossCount = 0 ∧ R.eventCount .transfer = 0 := by
  have hD : 0 ≤ δ * (R.eventCount .duplication : ℝ) := by positivity
  have hL : 0 ≤ κ * (R.lossCount : ℝ) := by positivity
  have hT : 0 ≤ τ * (R.eventCount .transfer : ℝ) := by positivity
  simp [cost, add_eq_zero_iff_of_nonneg (add_nonneg hD hL) hT,
    add_eq_zero_iff_of_nonneg hD hL, hd.ne', hl.ne', ht.ne', and_assoc]

/-- For a set `A` of candidate histories of the same input and real weights, the reported
histories are members of `A` of least score among **all** members of `A`, whose timing graphs
are acyclic. Thus filtering is after minimization; a costlier feasible history is not reported.
Sources: Stolzer et al. (2012), §§2.1–2.2,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
def Reported [Fintype G] (A : Set (History I)) (δ κ τ : ℝ) : Prop :=
  R ∈ A ∧ (∀ Q ∈ A, R.cost δ κ τ ≤ Q.cost δ κ τ) ∧ R.timingGraph.IsAcyclic

/-- For the same candidate set and the same real weights, any two histories surviving both
minimum-score selection and the feasibility check have equal score, not necessarily equal
annotations or equal event counts.
Sources: Derived here from Stolzer et al. (2012), §§2.1–2.2,
<https://doi.org/10.1093/bioinformatics/bts386>. -/
theorem cost_eq_of_reported [Fintype G] {A : Set (History I)} {Q : History I} {δ κ τ : ℝ}
    (hR : R.Reported A δ κ τ) (hQ : Q.Reported A δ κ τ) : R.cost δ κ τ = Q.cost δ κ τ :=
  le_antisymm (hR.2.1 Q hQ.1) (hQ.2.1 R hR.1)

end History
end Phylogenetics.DTLI
