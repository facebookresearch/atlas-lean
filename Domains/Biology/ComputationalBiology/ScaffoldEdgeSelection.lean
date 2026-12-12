/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.UnionFind.ConnectedComponents
public import Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
public import Domains.Biology.ComputationalBiology.ScaffoldingCount

/-!
# Selecting scored scaffold-graph edges

This file formalizes the graph-selection part of K. Sahlin et al., *BESST — Efficient
scaffolding of large fragmented assemblies* (2014), doi:10.1186/1471-2105-15-281,
Background, “Link inconsistency detection”, and Methods, “Scaffolding of larger contigs” and
“Scoring edges”. Numerical scores are not restated: every edge uses
`ScaffoldEdgeScore.linkScore`, including its placement law, variation score, dispersity score,
component cutoffs, and total score.

A paired-read library supplies one read length, mean and positive standard deviation for the
whole graph. A `LinkObservation` records a positive number of read pairs between oriented ends
of distinct contigs. The long-contig subgraph uses the source's strict cutoff
`length > μ + 4σ`.

The source says that a correct side of a long contig has at most one true partner in the order
obtained after removing short contigs. Here that claim is represented by a symmetric partial
partner map. An indexed link agrees with that layout only when both of its contigs are long and
its endpoints are partners. Consequently, two distinct eligible candidate edges at the same end
cannot both agree with the true long-contig layout: degree greater than one in that subgraph is
evidence that at least one link is erroneous.

Selection is generic in a weight so that the finite rule can be tested directly, and is then
specialized to the exact `linkScore`. A positive eligible edge is selected when its strongest
eligible competitor, divided by its own weight, is at most `0.9`. Hence selected edges form a
matching. `HighestTwoAtEnd` records genuine highest and second-highest incident edges; if the
second/highest ratio is strictly greater than `0.9`, no edge at that end is selected.

The source says components can be found by visiting every genome-graph edge and describes this
as `O(|E|)` time. Here `componentTraversal` runs the verified union-find connected-components
algorithm on a duplicate-free list containing every internal contig edge and selected adjacency
exactly once, and computes the actual genome-graph components. If that list has
`m = n + |S|` edges, the formal cost records at most `2m` MAKE-SET, `2m` FIND-SET and `2m`
UNION calls. This is a derived implementation and does **not** prove the source's running-time
claim: union-find parent-pointer work and the later component-label reads are not counted. The
call-count model is therefore stated explicitly rather than presented as an `O(|E|)` time bound;
`Cslib.Bioinformatics.Assembly.HiCBestBuddy.bestBuddyWeight_spec` is only a design analogue for
separating stored numerical weights from graph work.

Matching does not itself exclude circular scaffolds. Under an explicit acyclicity assumption,
`ScaffoldingCount.Admissible.card_reachable` supplies the derived certificate that every
component has exactly two telomeres.
-/

@[expose] public noncomputable section

open Batteries Cslib.Algorithms.Lean Finset Set SimpleGraph
open scoped NNReal

namespace Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection

open ScaffoldEdgeScore ScaffoldingCount

/-- An oriented end of one of `n` contigs. -/
abbrev ContigEnd (n : ℕ) := Fin n × Bool

/-- Parameters shared by every paired-read link in one sequencing library. -/
structure PairedReadLibrary where
  /-- Read length in bases. -/
  readLength : ℕ
  /-- Reads have positive length. -/
  readLength_pos : 0 < readLength
  /-- Mean insert length `μ`. -/
  mean : ℝ
  /-- Positive insert-length standard deviation `σ`. -/
  stdDev : ℝ
  /-- The standard deviation is positive. -/
  stdDev_pos : 0 < stdDev

/-- The nonnegative library variance `σ²` supplied to `ScaffoldEdgeScore.linkScore`. -/
def PairedReadLibrary.variance (L : PairedReadLibrary) : ℝ≥0 :=
  ⟨L.stdDev ^ 2, sq_nonneg L.stdDev⟩

/-- A positive library standard deviation gives a nonzero variance. -/
theorem PairedReadLibrary.variance_ne_zero (L : PairedReadLibrary) : L.variance ≠ 0 := by
  intro h
  have h' := congrArg (fun v : ℝ≥0 => (v : ℝ)) h
  change L.stdDev ^ 2 = 0 at h'
  nlinarith [L.stdDev_pos]

instance (L : PairedReadLibrary) : NeZero L.variance :=
  ⟨L.variance_ne_zero⟩

/-- A contig is long for a library when its length is strictly greater than `μ + 4σ`. -/
def IsLong (L : PairedReadLibrary) (length : ℕ) : Prop :=
  L.mean + 4 * L.stdDev < length

/-- One aggregated paired-read link between specified ends of two distinct contigs. -/
structure LinkObservation (n : ℕ) where
  /-- The first oriented contig end. -/
  first : ContigEnd n
  /-- The second oriented contig end. -/
  second : ContigEnd n
  /-- A scaffold link joins two different contigs. -/
  differentContigs : first.1 ≠ second.1
  /-- Estimated gap between the two contigs. -/
  gap : ℝ
  /-- Positive number of paired alignments aggregated into this graph edge. -/
  pairCount : ℕ
  /-- At least one read pair supports a recorded graph edge. -/
  pairCount_pos : 0 < pairCount
  /-- First-mate coordinates, increasing from the first contig's outer end toward the gap. -/
  firstPositions : Fin pairCount → ℝ
  /-- Second-mate coordinates, increasing from the second contig's gap-facing end away from it. -/
  secondPositions : Fin pairCount → ℝ

/-- The unordered scaffold-graph edge induced by a paired-read link. -/
def LinkObservation.edge {n : ℕ} (o : LinkObservation n) : Sym2 (ContigEnd n) :=
  s(o.first, o.second)

/-- A finite scaffold graph whose edges are distinct aggregated links from one library. -/
structure ScaffoldLinkGraph (n : ℕ) where
  /-- The paired-read library shared by all links. -/
  library : PairedReadLibrary
  /-- Length of each assembled contig. -/
  contigLength : Fin n → ℕ
  /-- The library's reads fit on every contig. -/
  readLength_fits : ∀ i, library.readLength ≤ contigLength i
  /-- Number of distinct paired-read graph edges. -/
  edgeCount : ℕ
  /-- Aggregated paired-read data for each graph edge. -/
  link : Fin edgeCount → LinkObservation n
  /-- Two indices never represent the same unordered contig-end edge. -/
  edge_injective : Function.Injective fun i => (link i).edge

/-- Feasible read/contig lengths for one graph edge and the graph's shared library. -/
def ScaffoldLinkGraph.edgeLengths {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : Lengths where
  read := G.library.readLength
  short := min (G.contigLength (G.link i).first.1)
    (G.contigLength (G.link i).second.1)
  long := max (G.contigLength (G.link i).first.1)
    (G.contigLength (G.link i).second.1)
  read_pos := G.library.readLength_pos
  fits := le_min (G.readLength_fits (G.link i).first.1)
    (G.readLength_fits (G.link i).second.1)
  ordered := min_le_max

/-- The exact existing variation-plus-dispersity score of an indexed paired-read link. -/
def ScaffoldLinkGraph.score {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : ℝ :=
  linkScore (G.edgeLengths i) G.library.mean G.library.variance (G.link i).gap
    (G.link i).firstPositions (G.link i).secondPositions

/-- Eligibility in the source's strict long-contig subgraph. -/
def ScaffoldLinkGraph.IsEligible {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : Prop :=
  IsLong G.library (G.contigLength (G.link i).first.1) ∧
    IsLong G.library (G.contigLength (G.link i).second.1)

/-- Two indexed links share a contig end. -/
def ScaffoldLinkGraph.ShareEnd {n : ℕ} (G : ScaffoldLinkGraph n)
    (i j : Fin G.edgeCount) : Prop :=
  ∃ x, x ∈ (G.link i).edge ∧ x ∈ (G.link j).edge

/-- Existing edge-score bounds specialize directly to every recorded link. -/
theorem ScaffoldLinkGraph.score_range {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : G.score i ∈ ({0} : Set ℝ) ∪ Ioc 1 2 := by
  simpa [ScaffoldLinkGraph.score] using
    linkScore_range (G.edgeLengths i) G.library.mean G.library.variance (G.link i).gap
      (G.link i).firstPositions (G.link i).secondPositions

/-- Every recorded link has a nonnegative score. -/
theorem ScaffoldLinkGraph.score_nonneg {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : 0 ≤ G.score i := by
  rcases G.score_range i with h | h
  · have hz : G.score i = 0 := by simpa using h
    simp [hz]
  · exact zero_le_one.trans h.1.le

/-- Every recorded link has score at most two. -/
theorem ScaffoldLinkGraph.score_le_two {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : G.score i ≤ 2 := by
  rcases G.score_range i with h | h
  · have hz : G.score i = 0 := by simpa using h
    simp [hz]
  · exact h.2

/-- The true order of retained long contigs, represented as a symmetric partial partner map on
contig ends. Short contigs have first been removed from this order. -/
structure TrueScaffoldLayout (n : ℕ) where
  /-- The unique true partner of an end, when it has one. -/
  partner : ContigEnd n → Option (ContigEnd n)
  /-- Partnership is symmetric. -/
  symmetric : ∀ x y, partner x = some y ↔ partner y = some x
  /-- A true adjacency joins different contigs. -/
  differentContigs : ∀ x y, partner x = some y → x.1 ≠ y.1

/-- An unordered edge agrees with the layout's partial partner map. -/
def TrueScaffoldLayout.Contains {n : ℕ} (L : TrueScaffoldLayout n)
    (e : Sym2 (ContigEnd n)) : Prop :=
  ∃ x y, e = s(x, y) ∧ L.partner x = some y

/-- Agreement of a concrete unordered pair with a true layout. -/
theorem TrueScaffoldLayout.contains_mk_iff {n : ℕ} (L : TrueScaffoldLayout n)
    (x y : ContigEnd n) : L.Contains s(x, y) ↔ L.partner x = some y := by
  constructor
  · rintro ⟨a, b, h, hab⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact (L.symmetric x y).mpr hab
  · intro h
    exact ⟨x, y, rfl, h⟩

/-- Two true-layout edges sharing an end are the same edge. -/
theorem TrueScaffoldLayout.eq_of_contains_of_common_end {n : ℕ}
    (L : TrueScaffoldLayout n) {e f : Sym2 (ContigEnd n)}
    (he : L.Contains e) (hf : L.Contains f) {x : ContigEnd n}
    (hxe : x ∈ e) (hxf : x ∈ f) : e = f := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      rw [L.contains_mk_iff] at he hf
      rcases Sym2.mem_iff.mp hxe with hxa | hxb
      · rcases Sym2.mem_iff.mp hxf with hxc | hxd
        · have hac : a = c := hxa.symm.trans hxc
          have hf' : L.partner a = some d := by simpa [hac] using hf
          have hbd : b = d := Option.some.inj (he.symm.trans hf')
          exact Sym2.eq_iff.mpr (Or.inl ⟨hac, hbd⟩)
        · have had : a = d := hxa.symm.trans hxd
          have hf' : L.partner d = some c := (L.symmetric d c).mpr hf
          have hf'' : L.partner a = some c := by simpa [had] using hf'
          have hbc : b = c := Option.some.inj (he.symm.trans hf'')
          exact Sym2.eq_iff.mpr (Or.inr ⟨had, hbc⟩)
      · rcases Sym2.mem_iff.mp hxf with hxc | hxd
        · have hbc : b = c := hxb.symm.trans hxc
          have he' : L.partner b = some a := (L.symmetric b a).mpr he
          have hf' : L.partner b = some d := by simpa [hbc] using hf
          have had : a = d := Option.some.inj (he'.symm.trans hf')
          exact Sym2.eq_iff.mpr (Or.inr ⟨had, hbc⟩)
        · have hbd : b = d := hxb.symm.trans hxd
          have he' : L.partner b = some a := (L.symmetric b a).mpr he
          have hf' : L.partner d = some c := (L.symmetric d c).mpr hf
          have hf'' : L.partner b = some c := by simpa [hbd] using hf'
          have hac : a = c := Option.some.inj (he'.symm.trans hf'')
          exact Sym2.eq_iff.mpr (Or.inl ⟨hac, hbd⟩)

/-- An indexed candidate agrees with the modeled true long-contig order when both endpoint
contigs pass the strict length cutoff and the endpoints are partners in that order. -/
def ScaffoldLinkGraph.AgreesWithLongLayout {n : ℕ} (G : ScaffoldLinkGraph n)
    (L : TrueScaffoldLayout n) (i : Fin G.edgeCount) : Prop :=
  G.IsEligible i ∧ L.Contains (G.link i).edge

/-- Two distinct eligible candidate edges at one end cannot both agree with the true order of the
long contigs. Under the source's long-contig model, this makes high degree in that subgraph
evidence that at least one link is erroneous. -/
theorem ScaffoldLinkGraph.not_both_layout_edges_of_conflict {n : ℕ}
    (G : ScaffoldLinkGraph n) (L : TrueScaffoldLayout n)
    {i j : Fin G.edgeCount} (hne : (G.link i).edge ≠ (G.link j).edge)
    (hshare : G.ShareEnd i j) :
    ¬(G.AgreesWithLongLayout L i ∧ G.AgreesWithLongLayout L j) := by
  rintro ⟨⟨-, hi⟩, ⟨-, hj⟩⟩
  obtain ⟨x, hxi, hxj⟩ := hshare
  exact hne (L.eq_of_contains_of_common_end hi hj hxi hxj)

/-- Weights of the other eligible graph edges sharing an end with edge `i`. -/
def ScaffoldLinkGraph.competingWeights {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) (i : Fin G.edgeCount) : Set ℝ :=
  {w | ∃ j, G.IsEligible j ∧ j ≠ i ∧ G.ShareEnd i j ∧ weight j = w}

/-- The strongest eligible weight competing with edge `i`; an empty competitor set has supremum
zero. -/
noncomputable def ScaffoldLinkGraph.runnerUpWeight {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) (i : Fin G.edgeCount) : ℝ :=
  sSup (G.competingWeights weight i)

/-- Generic deterministic selection: the candidate is eligible and positive, and its strongest
competitor divided by its own weight is at most `0.9`. -/
def ScaffoldLinkGraph.IsSelected {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) (i : Fin G.edgeCount) : Prop :=
  G.IsEligible i ∧ 0 < weight i ∧ G.runnerUpWeight weight i / weight i ≤ 9 / 10

/-- Numerical competitors specialized to the exact `linkScore`. -/
def ScaffoldLinkGraph.competingScores {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : Set ℝ :=
  G.competingWeights G.score i

/-- Strongest numerical competitor specialized to the exact `linkScore`. -/
noncomputable def ScaffoldLinkGraph.runnerUpScore {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : ℝ :=
  G.runnerUpWeight G.score i

/-- The source's selection rule specialized to the exact variation-plus-dispersity score. -/
def ScaffoldLinkGraph.IsRetained {n : ℕ} (G : ScaffoldLinkGraph n)
    (i : Fin G.edgeCount) : Prop :=
  G.IsSelected G.score i

private theorem ScaffoldLinkGraph.competingWeights_bddAbove {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    (i : Fin G.edgeCount) : BddAbove (G.competingWeights weight i) := by
  have hfin : (G.competingWeights weight i).Finite := by
    apply (Set.finite_range weight).subset
    rintro w ⟨j, -, -, -, rfl⟩
    exact Set.mem_range_self j
  exact hfin.bddAbove

/-- A selected edge is strictly higher-weighted than every eligible edge sharing either end. -/
theorem ScaffoldLinkGraph.weight_lt_of_competes_with_selected {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    {i j : Fin G.edgeCount} (hi : G.IsSelected weight i) (hj : G.IsEligible j)
    (hji : j ≠ i) (hshare : G.ShareEnd i j) : weight j < weight i := by
  have hmem : weight j ∈ G.competingWeights weight i :=
    ⟨j, hj, hji, hshare, rfl⟩
  have hle : weight j ≤ G.runnerUpWeight weight i :=
    le_csSup (G.competingWeights_bddAbove weight i) hmem
  have hratio := (div_le_iff₀ hi.2.1).mp hi.2.2
  have hscale : (9 / 10 : ℝ) * weight i < weight i := by
    have h := mul_lt_mul_of_pos_right (show (9 / 10 : ℝ) < 1 by norm_num) hi.2.1
    simpa using h
  exact (hle.trans hratio).trans_lt hscale

/-- A ratio strictly greater than `0.9` rejects the candidate edge. -/
theorem ScaffoldLinkGraph.not_isSelected_of_nine_tenths_lt_ratio {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    (i : Fin G.edgeCount)
    (h : 9 / 10 < G.runnerUpWeight weight i / weight i) :
    ¬G.IsSelected weight i := by
  intro hi
  exact (not_lt_of_ge hi.2.2) h

/-- A genuine highest and second-highest eligible pair of edges at one contig end. -/
structure ScaffoldLinkGraph.HighestTwoAtEnd {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) (x : ContigEnd n)
    (best second : Fin G.edgeCount) : Prop where
  /-- The highest edge is eligible. -/
  best_eligible : G.IsEligible best
  /-- The second-highest edge is eligible. -/
  second_eligible : G.IsEligible second
  /-- The two ranked edges are distinct. -/
  best_ne_second : best ≠ second
  /-- The highest edge is incident to the end. -/
  best_incident : x ∈ (G.link best).edge
  /-- The second-highest edge is incident to the end. -/
  second_incident : x ∈ (G.link second).edge
  /-- No eligible incident edge exceeds the highest weight. -/
  best_is_highest : ∀ i, G.IsEligible i → x ∈ (G.link i).edge →
    weight i ≤ weight best
  /-- No other eligible incident edge exceeds the second-highest weight. -/
  second_is_highest_other : ∀ i, G.IsEligible i → i ≠ best →
    x ∈ (G.link i).edge → weight i ≤ weight second

/-- If the second/highest ratio at an end is strictly greater than `0.9`, the source's rule makes
no decision at that end: none of its incident edges is selected. Equality at `0.9` still decides. -/
theorem ScaffoldLinkGraph.no_selection_at_end_of_close_highestTwo {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    {x : ContigEnd n} {best second : Fin G.edgeCount}
    (h : G.HighestTwoAtEnd weight x best second)
    (hclose : (9 / 10 : ℝ) * weight best < weight second) :
    ∀ i, x ∈ (G.link i).edge → ¬G.IsSelected weight i := by
  have hbest : 0 < weight best := by
    have hle := h.best_is_highest second h.second_eligible h.second_incident
    linarith
  intro i hxi hi
  by_cases hib : i = best
  · subst i
    have hmem : weight second ∈ G.competingWeights weight best :=
      ⟨second, h.second_eligible, h.best_ne_second.symm,
        ⟨x, h.best_incident, h.second_incident⟩, rfl⟩
    have hle : weight second ≤ G.runnerUpWeight weight best :=
      le_csSup (G.competingWeights_bddAbove weight best) hmem
    have hratio : (9 / 10 : ℝ) < G.runnerUpWeight weight best / weight best :=
      (lt_div_iff₀ hbest).2 (hclose.trans_le hle)
    exact G.not_isSelected_of_nine_tenths_lt_ratio weight best hratio hi
  · have hlt : weight best < weight i :=
      G.weight_lt_of_competes_with_selected weight hi h.best_eligible
        (Ne.symm hib) ⟨x, hxi, h.best_incident⟩
    exact (not_lt_of_ge (h.best_is_highest i hi.1 hxi)) hlt

/-- A retained exact-score edge strictly beats every eligible numerical competitor. -/
theorem ScaffoldLinkGraph.score_lt_of_competes_with_retained {n : ℕ}
    (G : ScaffoldLinkGraph n) {i j : Fin G.edgeCount}
    (hi : G.IsRetained i) (hj : G.IsEligible j) (hji : j ≠ i)
    (hshare : G.ShareEnd i j) : G.score j < G.score i :=
  G.weight_lt_of_competes_with_selected G.score hi hj hji hshare

/-- The close-highest-two no-decision theorem specialized to exact `linkScore` weights. -/
theorem ScaffoldLinkGraph.no_retention_at_end_of_close_highestTwo {n : ℕ}
    (G : ScaffoldLinkGraph n) {x : ContigEnd n} {best second : Fin G.edgeCount}
    (h : G.HighestTwoAtEnd G.score x best second)
    (hclose : (9 / 10 : ℝ) * G.score best < G.score second) :
    ∀ i, x ∈ (G.link i).edge → ¬G.IsRetained i :=
  G.no_selection_at_end_of_close_highestTwo G.score h hclose

/-- Indices selected for a supplied finite weight function. -/
noncomputable def ScaffoldLinkGraph.selectedIndices {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) : Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (G.IsSelected weight)

/-- Unordered contig-end edges selected for a supplied finite weight function. -/
noncomputable def ScaffoldLinkGraph.selectedEdges {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) : Finset (Sym2 (ContigEnd n)) :=
  (G.selectedIndices weight).image fun i => (G.link i).edge

/-- Indices retained by the exact `linkScore` rule. -/
noncomputable def ScaffoldLinkGraph.retainedIndices {n : ℕ} (G : ScaffoldLinkGraph n) :
    Finset (Fin G.edgeCount) :=
  G.selectedIndices G.score

/-- Unordered contig-end edges retained by the exact `linkScore` rule. -/
noncomputable def ScaffoldLinkGraph.retainedEdges {n : ℕ} (G : ScaffoldLinkGraph n) :
    Finset (Sym2 (ContigEnd n)) :=
  G.selectedEdges G.score

/-- A selected indexed edge belongs to the selected finite edge set. -/
theorem ScaffoldLinkGraph.edge_mem_selectedEdges_of_isSelected {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    {i : Fin G.edgeCount} (hi : G.IsSelected weight i) :
    (G.link i).edge ∈ G.selectedEdges weight := by
  classical
  rw [ScaffoldLinkGraph.selectedEdges, Finset.mem_image]
  exact ⟨i, by simpa [ScaffoldLinkGraph.selectedIndices] using hi, rfl⟩

/-- Two distinct selected indexed edges share no contig end. -/
theorem ScaffoldLinkGraph.selected_edges_disjoint {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    {i j : Fin G.edgeCount} (hi : G.IsSelected weight i) (hj : G.IsSelected weight j)
    (hne : (G.link i).edge ≠ (G.link j).edge) :
    ∀ x ∈ (G.link i).edge, x ∉ (G.link j).edge := by
  intro x hxi hxj
  have hij : i ≠ j := fun h => hne (congrArg (fun k => (G.link k).edge) h)
  exact lt_asymm
    (G.weight_lt_of_competes_with_selected weight hi hj.1 hij.symm ⟨x, hxi, hxj⟩)
    (G.weight_lt_of_competes_with_selected weight hj hi.1 hij ⟨x, hxj, hxi⟩)

/-- The finite set of edges selected for any supplied weights is a matching. -/
theorem ScaffoldLinkGraph.selectedEdges_matching {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) {e f : Sym2 (ContigEnd n)}
    (he : e ∈ G.selectedEdges weight) (hf : f ∈ G.selectedEdges weight)
    (hne : e ≠ f) : ∀ x ∈ e, x ∉ f := by
  classical
  rw [ScaffoldLinkGraph.selectedEdges, Finset.mem_image] at he hf
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := hf
  exact G.selected_edges_disjoint weight
    (by simpa [ScaffoldLinkGraph.selectedIndices] using hi)
    (by simpa [ScaffoldLinkGraph.selectedIndices] using hj) hne

/-- Every selected edge joins ends of distinct contigs. -/
theorem ScaffoldLinkGraph.selectedEdges_ne_fst {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) :
    ∀ x y, s(x, y) ∈ G.selectedEdges weight → x.1 ≠ y.1 := by
  classical
  intro x y hxy
  rw [ScaffoldLinkGraph.selectedEdges, Finset.mem_image] at hxy
  obtain ⟨i, -, h⟩ := hxy
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · subst x
    subst y
    exact (G.link i).differentContigs
  · subst y
    subst x
    exact (G.link i).differentContigs.symm

/-- At most one selected edge is incident to any contig end. -/
theorem ScaffoldLinkGraph.selectedEdges_unique {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ) :
    ∀ x y z, s(x, y) ∈ G.selectedEdges weight →
      s(x, z) ∈ G.selectedEdges weight → y = z := by
  intro x y z hxy hxz
  by_contra hyz
  have hne : s(x, y) ≠ s(x, z) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hyz h'
    · exact (G.selectedEdges_ne_fst weight x y hxy) (congrArg Prod.fst h').symm
  exact G.selectedEdges_matching weight hxy hxz hne x
    (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)

/-- Matching plus explicit acyclicity gives an admissible linear scaffolding invariant. -/
theorem ScaffoldLinkGraph.selectedEdges_admissible {n : ℕ} (G : ScaffoldLinkGraph n)
    (weight : Fin G.edgeCount → ℝ)
    (hacyclic : (genomeGraph (G.selectedEdges weight)).IsAcyclic) :
    Admissible (G.selectedEdges weight) :=
  ⟨G.selectedEdges_ne_fst weight, G.selectedEdges_unique weight, hacyclic⟩

/-- Under the explicit no-cycle assumption, every selected component has exactly two telomeres. -/
theorem ScaffoldLinkGraph.selected_component_telomeres {n : ℕ}
    (G : ScaffoldLinkGraph n) (weight : Fin G.edgeCount → ℝ)
    (hacyclic : (genomeGraph (G.selectedEdges weight)).IsAcyclic)
    (x : ContigEnd n) :
    #{y | IsTelomere (G.selectedEdges weight) y ∧
      (genomeGraph (G.selectedEdges weight)).Reachable x y} = 2 :=
  (G.selectedEdges_admissible weight hacyclic).card_reachable x

/-- Under the explicit no-cycle assumption, every exact-score retained component has exactly two
telomeres. -/
theorem ScaffoldLinkGraph.retained_component_telomeres {n : ℕ}
    (G : ScaffoldLinkGraph n)
    (hacyclic : (genomeGraph G.retainedEdges).IsAcyclic) (x : ContigEnd n) :
    #{y | IsTelomere G.retainedEdges y ∧
      (genomeGraph G.retainedEdges).Reachable x y} = 2 :=
  G.selected_component_telomeres G.score hacyclic x

/-! ### Visiting the actual genome-graph edges -/

/-- A bijection used only to present all `2n` contig ends to the finite union-find algorithm. -/
noncomputable def endEquivFin (n : ℕ) : ContigEnd n ≃ Fin (2 * n) :=
  (Fintype.equivFin (ContigEnd n)).trans
    (finCongr (by simp [Fintype.card_prod]; omega))

/-- The genome graph relabeled onto `Fin (2n)` for the component algorithm. -/
noncomputable def relabeledGenomeGraph {n : ℕ}
    (S : Finset (Sym2 (ContigEnd n))) : SimpleGraph (Fin (2 * n)) :=
  (genomeGraph S).map (endEquivFin n).toEmbedding

instance {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    DecidableRel (relabeledGenomeGraph S).Adj := by
  unfold relabeledGenomeGraph
  infer_instance

/-- One oriented pair for each edge of the relabeled genome graph. `Sym2.out` chooses an arbitrary
orientation but `componentEdgeList_map` proves that it neither adds nor drops an edge. -/
noncomputable def componentEdgeList {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    List (Fin (2 * n) × Fin (2 * n)) :=
  (relabeledGenomeGraph S).edgeFinset.toList.map fun e => e.out

/-- Re-forgetting the orientations in `componentEdgeList` recovers the edge list exactly. -/
theorem componentEdgeList_map {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    (componentEdgeList S).map (fun q => s(q.1, q.2)) =
      (relabeledGenomeGraph S).edgeFinset.toList := by
  simp only [componentEdgeList, List.map_map]
  generalize (relabeledGenomeGraph S).edgeFinset.toList = E
  induction E with
  | nil => rfl
  | cons e E ih =>
    change s(e.out.1, e.out.2) :: _ = e :: E
    have he : s(e.out.1, e.out.2) = e := e.out_eq
    rw [he, ih]

/-- The traversal list contains no duplicate oriented edge pairs. -/
theorem componentEdgeList_nodup {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    (componentEdgeList S).Nodup := by
  rw [componentEdgeList]
  apply List.Nodup.map (fun e f h => ?_) (Finset.nodup_toList _)
  have hef : s(e.out.1, e.out.2) = s(f.out.1, f.out.2) := congrArg _ h
  exact e.out_eq.symm.trans (hef.trans f.out_eq)

/-- The simple graph represented by the traversal's input list is the relabeled genome graph. -/
theorem componentEdgeList_graph {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    SimpleGraph.fromEdgeSet
      {e | e ∈ (componentEdgeList S).map (fun q => s(q.1, q.2))} =
      relabeledGenomeGraph S := by
  rw [componentEdgeList_map]
  ext a b
  simp [SimpleGraph.mem_edgeFinset]

/-- With no within-contig adjacency in `S`, the traversal list has exactly the `n` internal contig
edges and the `|S|` supplied adjacencies. -/
theorem componentEdgeList_length {n : ℕ} (S : Finset (Sym2 (ContigEnd n)))
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) :
    (componentEdgeList S).length = n + S.card := by
  rw [componentEdgeList, List.length_map, Finset.length_toList]
  calc
    (relabeledGenomeGraph S).edgeFinset.card = (genomeGraph S).edgeFinset.card := by
      unfold relabeledGenomeGraph
      exact SimpleGraph.card_edgeFinset_map (endEquivFin n).toEmbedding (genomeGraph S)
    _ = n + S.card := by
      rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,
        ncard_edgeSet_genomeGraph hne]

/-- Visit every internal-contig or selected-adjacency edge once and compute connected components
with the canonical union-find algorithm. The cost records MAKE-SET, FIND-SET and UNION calls. -/
noncomputable def componentTraversal {n : ℕ} (S : Finset (Sym2 (ContigEnd n))) :
    TimeM (ℕ × ℕ × ℕ) {u : UnionFind // u.size = 2 * n} :=
  UnionFind.connectedComponents (2 * n) (componentEdgeList S)

/-- The component label read from the traversal's resulting union-find state for one contig end.
This `rootD` read is not charged to `componentTraversal`'s recorded call counts. -/
noncomputable def componentMap {n : ℕ} (S : Finset (Sym2 (ContigEnd n)))
    (x : ContigEnd n) : ℕ :=
  (componentTraversal S).ret.val.rootD (endEquivFin n x).val

/-- Two ends receive the same computed component label exactly when they are connected in the
actual genome graph. -/
theorem componentMap_eq_iff_reachable {n : ℕ}
    (S : Finset (Sym2 (ContigEnd n))) (x y : ContigEnd n) :
    componentMap S x = componentMap S y ↔ (genomeGraph S).Reachable x y := by
  change UnionFind.Equiv (componentTraversal S).ret.val (endEquivFin n x).val
      (endEquivFin n y).val ↔ _
  rw [componentTraversal, UnionFind.connectedComponents_equiv_iff_reachable,
    componentEdgeList_graph]
  exact SimpleGraph.Iso.reachable_iff
    (φ := SimpleGraph.Iso.map (endEquivFin n) (genomeGraph S))

/-- The traversal computes the actual genome-graph components and has linear primitive-call counts
in its edge list. More precisely, for `m = n + |S|`, every recorded MAKE-SET, FIND-SET or UNION
call count is at most `2m`, and FIND-SET is exactly `2m`. The bound `2n ≤ 2m` comes from the
internal contig edge incident to every end. These counts do not bound parent-pointer work or the
subsequent `componentMap` label reads. -/
theorem componentTraversal_spec {n : ℕ} (S : Finset (Sym2 (ContigEnd n)))
    (hne : ∀ x y, s(x, y) ∈ S → x.1 ≠ y.1) :
    (∀ x y : ContigEnd n,
      componentMap S x = componentMap S y ↔ (genomeGraph S).Reachable x y) ∧
    (componentEdgeList S).length = n + S.card ∧
    let m := n + S.card
    (componentTraversal S).time.1 ≤ 2 * m ∧
      (componentTraversal S).time.2.1 = 2 * m ∧
      (componentTraversal S).time.2.2 ≤ 2 * m := by
  have hreach (x y : ContigEnd n) :
      componentMap S x = componentMap S y ↔
        (genomeGraph S).Reachable x y :=
    componentMap_eq_iff_reachable S x y
  have hlen := componentEdgeList_length S hne
  refine ⟨hreach, hlen, ?_⟩
  dsimp only
  have ht := UnionFind.connectedComponents_time_spec (2 * n) (componentEdgeList S)
  change
    (UnionFind.connectedComponents (2 * n) (componentEdgeList S)).time.1 ≤
        2 * (n + S.card) ∧
      (UnionFind.connectedComponents (2 * n) (componentEdgeList S)).time.2.1 =
        2 * (n + S.card) ∧
      (UnionFind.connectedComponents (2 * n) (componentEdgeList S)).time.2.2 ≤
        2 * (n + S.card)
  rw [ht.1, hlen]
  refine ⟨?_, ?_, ?_⟩
  · change 2 * n ≤ 2 * (n + S.card)
    omega
  · rfl
  · change 2 * n - Nat.card
        (SimpleGraph.fromEdgeSet {e | e ∈ (componentEdgeList S).map
          (fun p => s(p.1, p.2))}).ConnectedComponent ≤ 2 * (n + S.card)
    omega

/-- **Scored scaffold edges give a matching and bounded union-find call counts.** Let `G` be a
finite graph of distinct paired-read links from one library, scored exactly by
`ScaffoldEdgeScore.linkScore`, and let `layout` model the true order of the long contigs after
short contigs have been removed. Then:

1. two distinct eligible candidate edges sharing an end cannot both agree with `layout`, so high
   degree in the long-contig subgraph is evidence that at least one link is erroneous (source
   Methods, “Scaffolding of larger contigs” and “Scoring edges”);
2. every retained eligible edge strictly beats every eligible competitor (source selection rule);
3. if genuine highest and second-highest incident scores have ratio strictly above `0.9`, no edge
   at that end is retained; equality at `0.9` still permits a decision (source no-decision rule);
4. the retained edges form a matching (derived here);
5. under the explicit no-cycle consistency assumption, they are `Admissible` and every component
   has exactly two telomeres (derived here from `ScaffoldingCount`);
6. a derived union-find traversal computes genome-graph reachability and records at most twice the
   number of genome-graph edges in each primitive call count.

Clause 6 formalizes an edge list that contains each genome-graph edge exactly once, but only counts
MAKE-SET, FIND-SET and UNION calls. It does not count find-path work or subsequent label reads, and
therefore does not prove the source's `O(|E|)` running-time claim in Background,
“Link inconsistency detection”.

Source: K. Sahlin et al., *BESST — Efficient scaffolding of large fragmented assemblies*, BMC
Bioinformatics 15 (2014), 281, doi:10.1186/1471-2105-15-281, Background “Link inconsistency
detection”, and Methods “Scaffolding of larger contigs” and “Scoring edges”. -/
public theorem scaffoldEdgeSelection_matching_and_componentCallCounts {n : ℕ}
    (G : ScaffoldLinkGraph n) (layout : TrueScaffoldLayout n) :
    (∀ i j, (G.link i).edge ≠ (G.link j).edge → G.ShareEnd i j →
      ¬(G.AgreesWithLongLayout layout i ∧ G.AgreesWithLongLayout layout j)) ∧
    (∀ i, G.IsRetained i → ∀ j, G.IsEligible j → j ≠ i →
      G.ShareEnd i j → G.score j < G.score i) ∧
    (∀ x best second, G.HighestTwoAtEnd G.score x best second →
      (9 / 10 : ℝ) * G.score best < G.score second →
      ∀ i, x ∈ (G.link i).edge → ¬G.IsRetained i) ∧
    (∀ e ∈ G.retainedEdges, ∀ f ∈ G.retainedEdges, e ≠ f →
      ∀ x ∈ e, x ∉ f) ∧
    ((genomeGraph G.retainedEdges).IsAcyclic →
      Admissible G.retainedEdges ∧ ∀ x,
        #{y | IsTelomere G.retainedEdges y ∧
          (genomeGraph G.retainedEdges).Reachable x y} = 2) ∧
    ((∀ x y : ContigEnd n,
      componentMap G.retainedEdges x = componentMap G.retainedEdges y ↔
        (genomeGraph G.retainedEdges).Reachable x y) ∧
      (componentEdgeList G.retainedEdges).length = n + G.retainedEdges.card ∧
      let m := n + G.retainedEdges.card
      (componentTraversal G.retainedEdges).time.1 ≤ 2 * m ∧
        (componentTraversal G.retainedEdges).time.2.1 = 2 * m ∧
        (componentTraversal G.retainedEdges).time.2.2 ≤ 2 * m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hne hshare
    exact G.not_both_layout_edges_of_conflict layout hne hshare
  · intro i hi j hj hji hshare
    exact G.score_lt_of_competes_with_retained hi hj hji hshare
  · intro x best second h hclose i hi
    exact G.no_retention_at_end_of_close_highestTwo h hclose i hi
  · intro e he f hf hne x hxe
    exact G.selectedEdges_matching G.score he hf hne x hxe
  · intro hacyclic
    exact ⟨G.selectedEdges_admissible G.score hacyclic,
      G.retained_component_telomeres hacyclic⟩
  · exact componentTraversal_spec G.retainedEdges (G.selectedEdges_ne_fst G.score)

end Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection
