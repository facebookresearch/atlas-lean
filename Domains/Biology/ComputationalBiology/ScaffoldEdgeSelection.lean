/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Domains.Biology.ComputationalBiology.ScaffoldEdgeScore
public import Domains.Biology.ComputationalBiology.ScaffoldingCount

/-!
# Selecting scored scaffold-graph edges

This file formalizes the graph-selection part of K. Sahlin et al., *BESST — Efficient scaffolding
of large fragmented assemblies* (2014), doi:10.1186/1471-2105-15-281, Background, “Formalizing
scaffolding”, and Methods, “Scoring edges”. Numerical scores are not redefined here: every edge
uses `ScaffoldEdgeScore.linkScore`, including its placement law, variation score, dispersity score,
component cutoffs, and total score.

A `LinkObservation` records paired-read coordinates between two ends of distinct contigs. The
long-contig subgraph uses the source's strict cutoff `length > μ + 4σ`. Among its eligible edges,
`IsRetained` keeps a positive-scoring edge exactly when

`strongest competing score / candidate score ≤ 0.9`.

Thus a ratio strictly greater than `0.9` abstains, as stated in the source. A retained edge is
strictly stronger than every eligible edge sharing either end, so retained edges form a matching.
The graph-theoretic conclusion distinguishes that proved matching from the additional consistency
condition needed to exclude circular scaffolds: if the genome graph containing the internal contig
edges is acyclic, `ScaffoldingCount.Admissible.card_reachable` certifies exactly two telomeres in
each component, hence a simple linear scaffold path.

Finally, `selectionPass` models the final deterministic scan once edge scores and each edge's
strongest competing score have been stored. It charges five high-level operations per edge: two
long-contig comparisons, a positivity comparison, one division, and the `0.9` comparison. Reads of
stored values are free. This is a truthful one-pass `O(|E|)` bound for the selection pass, analogous
to (but distinct from) `HiCBestBuddy.bestBuddyWeight_spec`.
-/

@[expose] public noncomputable section

open Cslib.Algorithms.Lean Finset Set SimpleGraph
open scoped NNReal

namespace Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection

open ScaffoldEdgeScore ScaffoldingCount

/-- A contig is long for a library when its length is strictly greater than `μ + 4σ`. -/
def IsLong (μ σ : ℝ) (length : ℕ) : Prop :=
  μ + 4 * σ < length

/-- The nonnegative library variance `σ²` supplied to the existing edge-score model. -/
def libraryVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- A positive standard deviation gives a nonzero variance parameter. -/
theorem libraryVariance_ne_zero {σ : ℝ} (hσ : 0 < σ) : libraryVariance σ ≠ 0 := by
  intro h
  have h' := congrArg (fun v : ℝ≥0 => (v : ℝ)) h
  change σ ^ 2 = 0 at h'
  nlinarith

/-- One aggregated paired-read link between specified ends of two distinct contigs. The read length
is required to fit both contigs, so `lengths` produces the feasible `Lengths` input expected by
`ScaffoldEdgeScore.linkScore`. The coordinate arrays contain the paired alignments supporting this
one graph edge. -/
structure LinkObservation {n : ℕ} (contigLength : Fin n → ℕ) where
  /-- The first oriented contig end. -/
  first : Fin n × Bool
  /-- The second oriented contig end. -/
  second : Fin n × Bool
  /-- A scaffold link joins two different contigs. -/
  differentContigs : first.1 ≠ second.1
  /-- Read length of the paired-read library. -/
  readLength : ℕ
  /-- Reads have positive length. -/
  readLength_pos : 0 < readLength
  /-- A read fits on the first contig. -/
  readLength_le_first : readLength ≤ contigLength first.1
  /-- A read fits on the second contig. -/
  readLength_le_second : readLength ≤ contigLength second.1
  /-- Estimated gap between the two contigs. -/
  gap : ℝ
  /-- Number of paired alignments aggregated into this graph edge. -/
  pairCount : ℕ
  /-- Coordinates of the first mates in the gap-facing frame. -/
  firstPositions : Fin pairCount → ℝ
  /-- Coordinates of the second mates in the gap-facing frame. -/
  secondPositions : Fin pairCount → ℝ

/-- The unordered scaffold-graph edge induced by a paired-read link. -/
def LinkObservation.edge {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) : Sym2 (Fin n × Bool) :=
  s(o.first, o.second)

/-- Feasible read/contig lengths for the existing placement and score model. -/
def LinkObservation.lengths {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) : Lengths where
  read := o.readLength
  short := min (contigLength o.first.1) (contigLength o.second.1)
  long := max (contigLength o.first.1) (contigLength o.second.1)
  read_pos := o.readLength_pos
  fits := le_min o.readLength_le_first o.readLength_le_second
  ordered := min_le_max

/-- The existing variation-plus-dispersity score of this paired-read link, at variance `σ²`. -/
def LinkObservation.score {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) (μ σ : ℝ) (hσ : 0 < σ) : ℝ := by
  letI : NeZero (libraryVariance σ) := ⟨libraryVariance_ne_zero hσ⟩
  exact linkScore o.lengths μ (libraryVariance σ) o.gap o.firstPositions o.secondPositions

/-- A link is eligible when both incident contigs satisfy the source's strict long-contig cutoff. -/
def LinkObservation.IsEligible {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) (μ σ : ℝ) : Prop :=
  IsLong μ σ (contigLength o.first.1) ∧ IsLong μ σ (contigLength o.second.1)

/-- Existing edge-score bounds specialize directly to every recorded link. -/
theorem LinkObservation.score_range {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) (μ σ : ℝ) (hσ : 0 < σ) :
    o.score μ σ hσ ∈ ({0} : Set ℝ) ∪ Ioc 1 2 := by
  let _ : NeZero (libraryVariance σ) := ⟨libraryVariance_ne_zero hσ⟩
  simpa [LinkObservation.score] using
    linkScore_range o.lengths μ (libraryVariance σ) o.gap o.firstPositions o.secondPositions

/-- Every recorded link has a nonnegative score. -/
theorem LinkObservation.score_nonneg {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) (μ σ : ℝ) (hσ : 0 < σ) :
    0 ≤ o.score μ σ hσ := by
  rcases o.score_range μ σ hσ with h | h
  · have hz : o.score μ σ hσ = 0 := by simpa using h
    simp [hz]
  · exact zero_le_one.trans h.1.le

/-- Every recorded link has score at most two. -/
theorem LinkObservation.score_le_two {n : ℕ} {contigLength : Fin n → ℕ}
    (o : LinkObservation contigLength) (μ σ : ℝ) (hσ : 0 < σ) :
    o.score μ σ hσ ≤ 2 := by
  rcases o.score_range μ σ hσ with h | h
  · have hz : o.score μ σ hσ = 0 := by simpa using h
    simp [hz]
  · exact h.2

/-- A finite scaffold graph whose edges are the distinct aggregated paired-read links. -/
structure ScaffoldLinkGraph (n : ℕ) where
  /-- Length of each assembled contig. -/
  contigLength : Fin n → ℕ
  /-- Number of distinct paired-read graph edges. -/
  edgeCount : ℕ
  /-- Aggregated paired-read data for each graph edge. -/
  link : Fin edgeCount → LinkObservation contigLength
  /-- Two indices never represent the same unordered contig-end edge. -/
  edge_injective : Function.Injective fun i => (link i).edge

/-- The exact existing score attached to an indexed graph edge. -/
def ScaffoldLinkGraph.score {n : ℕ} (G : ScaffoldLinkGraph n) (μ σ : ℝ) (hσ : 0 < σ)
    (i : Fin G.edgeCount) : ℝ :=
  (G.link i).score μ σ hσ

/-- Eligibility in the long-contig subgraph. -/
def ScaffoldLinkGraph.IsEligible {n : ℕ} (G : ScaffoldLinkGraph n) (μ σ : ℝ)
    (i : Fin G.edgeCount) : Prop :=
  (G.link i).IsEligible μ σ

/-- Two indexed links share a contig end. -/
def ScaffoldLinkGraph.ShareEnd {n : ℕ} (G : ScaffoldLinkGraph n)
    (i j : Fin G.edgeCount) : Prop :=
  ∃ x, x ∈ (G.link i).edge ∧ x ∈ (G.link j).edge

/-- The source's biological invariant for links marked `correct`: two correct eligible links that
share a contig end must be the same graph edge. -/
def ScaffoldLinkGraph.OnePartnerPerEnd {n : ℕ} (G : ScaffoldLinkGraph n)
    (correct : Fin G.edgeCount → Prop) (μ σ : ℝ) : Prop :=
  ∀ i j, correct i → correct j → G.IsEligible μ σ i → G.IsEligible μ σ j →
    G.ShareEnd i j → (G.link i).edge = (G.link j).edge

/-- Under the one-partner-per-end invariant, two distinct eligible edges at one end cannot
both be correct. This is the precise sense in which degree greater than one is evidence of a
linking error. -/
theorem ScaffoldLinkGraph.not_both_correct_of_conflict {n : ℕ} (G : ScaffoldLinkGraph n)
    {correct : Fin G.edgeCount → Prop} {μ σ : ℝ} (hpartner : G.OnePartnerPerEnd correct μ σ)
    {i j : Fin G.edgeCount} (hi : G.IsEligible μ σ i) (hj : G.IsEligible μ σ j)
    (hne : (G.link i).edge ≠ (G.link j).edge) (hshare : G.ShareEnd i j) :
    ¬(correct i ∧ correct j) := by
  rintro ⟨hci, hcj⟩
  exact hne (hpartner i j hci hcj hi hj hshare)

/-- Scores of the other eligible graph edges sharing an end with edge `i`. -/
def ScaffoldLinkGraph.competingScores {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (i : Fin G.edgeCount) : Set ℝ :=
  {w | ∃ j, G.IsEligible μ σ j ∧ j ≠ i ∧ G.ShareEnd i j ∧ G.score μ σ hσ j = w}

/-- The strongest score among the eligible graph edges competing with edge `i`. For no competitor,
`Real.sSup ∅ = 0`, so a positive isolated edge may be retained. -/
noncomputable def ScaffoldLinkGraph.runnerUpScore {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (i : Fin G.edgeCount) : ℝ :=
  sSup (G.competingScores μ σ hσ i)

/-- The deterministic BESST edge-selection rule. The numerator is the strongest eligible competing
edge and the denominator is the candidate. The non-strict `≤ 0.9` implements abstention only when
the source's runner-up/best ratio is *higher* than `0.9`. -/
def ScaffoldLinkGraph.IsRetained {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (i : Fin G.edgeCount) : Prop :=
  G.IsEligible μ σ i ∧ 0 < G.score μ σ hσ i ∧
    G.runnerUpScore μ σ hσ i / G.score μ σ hσ i ≤ 9 / 10

/-- Indices selected by the deterministic score rule. -/
noncomputable def ScaffoldLinkGraph.retainedIndices {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) : Finset (Fin G.edgeCount) := by
  classical
  exact Finset.univ.filter (G.IsRetained μ σ hσ)

/-- Unordered contig-end edges selected by the deterministic score rule. -/
noncomputable def ScaffoldLinkGraph.retainedEdges {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) : Finset (Sym2 (Fin n × Bool)) :=
  (G.retainedIndices μ σ hσ).image fun i => (G.link i).edge

private theorem ScaffoldLinkGraph.competingScores_bddAbove {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (i : Fin G.edgeCount) :
    BddAbove (G.competingScores μ σ hσ i) := by
  refine ⟨2, ?_⟩
  rintro w ⟨j, -, -, -, rfl⟩
  exact (G.link j).score_le_two μ σ hσ

/-- A retained edge is strictly higher-scoring than every other eligible edge sharing either end. -/
theorem ScaffoldLinkGraph.score_lt_of_competes_with_retained {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) {i j : Fin G.edgeCount}
    (hi : G.IsRetained μ σ hσ i) (hj : G.IsEligible μ σ j) (hji : j ≠ i)
    (hshare : G.ShareEnd i j) :
    G.score μ σ hσ j < G.score μ σ hσ i := by
  have hmem : G.score μ σ hσ j ∈ G.competingScores μ σ hσ i :=
    ⟨j, hj, hji, hshare, rfl⟩
  have hle : G.score μ σ hσ j ≤ G.runnerUpScore μ σ hσ i :=
    le_csSup (G.competingScores_bddAbove μ σ hσ i) hmem
  have hratio := (div_le_iff₀ hi.2.1).mp hi.2.2
  have hscale : (9 / 10 : ℝ) * G.score μ σ hσ i < G.score μ σ hσ i := by
    have h := mul_lt_mul_of_pos_right (show (9 / 10 : ℝ) < 1 by norm_num) hi.2.1
    simpa using h
  exact (hle.trans hratio).trans_lt hscale

/-- A ratio strictly greater than `0.9` causes abstention. This fixes the source's ratio
direction as `runner-up / candidate`, not its reciprocal. -/
theorem ScaffoldLinkGraph.not_isRetained_of_nine_tenths_lt_ratio {n : ℕ}
    (G : ScaffoldLinkGraph n) (μ σ : ℝ) (hσ : 0 < σ) (i : Fin G.edgeCount)
    (h : 9 / 10 < G.runnerUpScore μ σ hσ i / G.score μ σ hσ i) :
    ¬G.IsRetained μ σ hσ i := by
  intro hi
  exact (not_lt_of_ge hi.2.2) h

/-- Two distinct retained graph edges share no contig end. -/
theorem ScaffoldLinkGraph.retained_edges_disjoint {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) {i j : Fin G.edgeCount}
    (hi : G.IsRetained μ σ hσ i) (hj : G.IsRetained μ σ hσ j)
    (hne : (G.link i).edge ≠ (G.link j).edge) :
    ∀ x ∈ (G.link i).edge, x ∉ (G.link j).edge := by
  intro x hxi hxj
  have hij : i ≠ j := fun h => hne (congrArg (fun k => (G.link k).edge) h)
  exact lt_asymm
    (G.score_lt_of_competes_with_retained μ σ hσ hi hj.1 hij.symm ⟨x, hxi, hxj⟩)
    (G.score_lt_of_competes_with_retained μ σ hσ hj hi.1 hij ⟨x, hxj, hxi⟩)

/-- The finite set of retained edges is a matching. -/
theorem ScaffoldLinkGraph.retainedEdges_matching {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) {e f : Sym2 (Fin n × Bool)}
    (he : e ∈ G.retainedEdges μ σ hσ) (hf : f ∈ G.retainedEdges μ σ hσ) (hne : e ≠ f) :
    ∀ x ∈ e, x ∉ f := by
  classical
  rw [ScaffoldLinkGraph.retainedEdges, Finset.mem_image] at he hf
  obtain ⟨i, hi, rfl⟩ := he
  obtain ⟨j, hj, rfl⟩ := hf
  exact G.retained_edges_disjoint μ σ hσ (by simpa [ScaffoldLinkGraph.retainedIndices] using hi)
    (by simpa [ScaffoldLinkGraph.retainedIndices] using hj) hne

/-- Every retained edge joins ends of distinct contigs. -/
theorem ScaffoldLinkGraph.retainedEdges_ne_fst {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) :
    ∀ x y, s(x, y) ∈ G.retainedEdges μ σ hσ → x.1 ≠ y.1 := by
  classical
  intro x y hxy
  rw [ScaffoldLinkGraph.retainedEdges, Finset.mem_image] at hxy
  obtain ⟨i, -, h⟩ := hxy
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · subst x
    subst y
    exact (G.link i).differentContigs
  · subst y
    subst x
    exact (G.link i).differentContigs.symm

/-- At most one retained edge is incident to any contig end, in the form required by
`ScaffoldingCount.Admissible`. -/
theorem ScaffoldLinkGraph.retainedEdges_unique {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) :
    ∀ x y z, s(x, y) ∈ G.retainedEdges μ σ hσ →
      s(x, z) ∈ G.retainedEdges μ σ hσ → y = z := by
  intro x y z hxy hxz
  by_contra hyz
  have hne : s(x, y) ≠ s(x, z) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact hyz h'
    · exact (G.retainedEdges_ne_fst μ σ hσ x y hxy) (congrArg Prod.fst h').symm
  exact G.retainedEdges_matching μ σ hσ hxy hxz hne x
    (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)

/-- Matching plus explicit acyclicity of the genome graph gives an admissible linear scaffolding. -/
theorem ScaffoldLinkGraph.retainedEdges_admissible {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ)
    (hacyclic : (genomeGraph (G.retainedEdges μ σ hσ)).IsAcyclic) :
    Admissible (G.retainedEdges μ σ hσ) :=
  ⟨G.retainedEdges_ne_fst μ σ hσ, G.retainedEdges_unique μ σ hσ, hacyclic⟩

/-- With the explicit no-cycle consistency assumption, every selected scaffold component has exactly
two telomeres, the path certificate supplied by `ScaffoldingCount.Admissible.card_reachable`. -/
theorem ScaffoldLinkGraph.retained_components_are_paths {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ)
    (hacyclic : (genomeGraph (G.retainedEdges μ σ hσ)).IsAcyclic) (x : Fin n × Bool) :
    #{y | IsTelomere (G.retainedEdges μ σ hσ) y ∧
      (genomeGraph (G.retainedEdges μ σ hσ)).Reachable x y} = 2 :=
  (G.retainedEdges_admissible μ σ hσ hacyclic).card_reachable x

open Classical in
/-- One final pass over the scored edges. The supplied value at `i` is intended to be the already
stored strongest eligible score competing with edge `i`; `selectionPass_spec` makes that premise
explicit. The output has one deterministic `some edge`/`none` decision per input edge. -/
noncomputable def ScaffoldLinkGraph.selectionPass {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (storedRunnerUp : Fin G.edgeCount → ℝ) :
    TimeM ℕ (List (Option (Sym2 (Fin n × Bool)))) :=
  (List.finRange G.edgeCount).mapM fun i => do
    TimeM.tick 5
    pure (if G.IsEligible μ σ i ∧ 0 < G.score μ σ hσ i ∧
        storedRunnerUp i / G.score μ σ hσ i ≤ 9 / 10 then
      some (G.link i).edge
    else none)

open Classical in
/-- If the stored values are the strongest eligible competing scores, the one-pass evaluator returns
exactly the deterministic retained-edge flags and charges `5 * |E|` high-level operations. -/
theorem ScaffoldLinkGraph.selectionPass_spec {n : ℕ} (G : ScaffoldLinkGraph n)
    (μ σ : ℝ) (hσ : 0 < σ) (storedRunnerUp : Fin G.edgeCount → ℝ)
    (hstored : ∀ i, storedRunnerUp i = G.runnerUpScore μ σ hσ i) :
    G.selectionPass μ σ hσ storedRunnerUp =
      ⟨List.ofFn fun i => if G.IsRetained μ σ hσ i then some (G.link i).edge else none,
        5 * G.edgeCount⟩ := by
  have hmap (L : List (Fin G.edgeCount)) :
      L.mapM (fun i => do
          TimeM.tick 5
          pure (if G.IsEligible μ σ i ∧ 0 < G.score μ σ hσ i ∧
              storedRunnerUp i / G.score μ σ hσ i ≤ 9 / 10 then
            some (G.link i).edge
          else none) : Fin G.edgeCount → TimeM ℕ (Option (Sym2 (Fin n × Bool)))) =
        ⟨L.map fun i => if G.IsEligible μ σ i ∧ 0 < G.score μ σ hσ i ∧
              storedRunnerUp i / G.score μ σ hσ i ≤ 9 / 10 then
            some (G.link i).edge
          else none, 5 * L.length⟩ := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.mapM_cons, ih]
      ext <;> simp
      ring
  rw [ScaffoldLinkGraph.selectionPass, hmap, List.ofFn_eq_map, List.length_finRange]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [hstored i]
  by_cases h : G.IsEligible μ σ i ∧ 0 < G.score μ σ hσ i ∧
      G.runnerUpScore μ σ hσ i / G.score μ σ hσ i ≤ 9 / 10
  · simp [ScaffoldLinkGraph.IsRetained, h]
  · simp [ScaffoldLinkGraph.IsRetained, h]

open Classical in
/-- **Link variation and dispersity scores for scaffold-graph edges.** For a finite graph of
distinct paired-read links, both endpoints must exceed the strict `μ + 4σ` cutoff and every
numerical weight is the existing `ScaffoldEdgeScore.linkScore`. Assume only the source's biological
one-partner-per-end invariant for links marked `correct`. Then:

1. two distinct eligible edges sharing an end cannot both be correct, so high degree is error
   evidence;
2. every retained edge is strictly higher-scoring than each eligible competitor;
3. a strongest-competitor/candidate ratio above `0.9` causes abstention;
4. the retained edges form a matching;
5. if the genome graph, including internal contig edges, is acyclic, every component has exactly two
   telomeres and therefore is a simple linear scaffold path;
6. with strongest competing scores stored, one deterministic pass returns the retained-edge flags
   in exactly `5 * |E|` charged high-level operations.

The acyclicity premise in item 5 is explicit: local score comparisons rule out branching, but cannot
by themselves rule out a circular scaffold. -/
public theorem scaffoldEdgeSelection_spec {n : ℕ} (G : ScaffoldLinkGraph n)
    (correct : Fin G.edgeCount → Prop) (μ σ : ℝ) (hσ : 0 < σ)
    (hpartner : G.OnePartnerPerEnd correct μ σ) :
    (∀ i j, G.IsEligible μ σ i → G.IsEligible μ σ j →
      (G.link i).edge ≠ (G.link j).edge → G.ShareEnd i j → ¬(correct i ∧ correct j)) ∧
    (∀ i, G.IsRetained μ σ hσ i → ∀ j, G.IsEligible μ σ j → j ≠ i →
      G.ShareEnd i j → G.score μ σ hσ j < G.score μ σ hσ i) ∧
    (∀ i, 9 / 10 < G.runnerUpScore μ σ hσ i / G.score μ σ hσ i →
      ¬G.IsRetained μ σ hσ i) ∧
    (∀ e ∈ G.retainedEdges μ σ hσ, ∀ f ∈ G.retainedEdges μ σ hσ, e ≠ f →
      ∀ x ∈ e, x ∉ f) ∧
    ((genomeGraph (G.retainedEdges μ σ hσ)).IsAcyclic → ∀ x,
      #{y | IsTelomere (G.retainedEdges μ σ hσ) y ∧
        (genomeGraph (G.retainedEdges μ σ hσ)).Reachable x y} = 2) ∧
    ∀ storedRunnerUp : Fin G.edgeCount → ℝ,
      (∀ i, storedRunnerUp i = G.runnerUpScore μ σ hσ i) →
      G.selectionPass μ σ hσ storedRunnerUp =
        ⟨List.ofFn fun i => if G.IsRetained μ σ hσ i then some (G.link i).edge else none,
          5 * G.edgeCount⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hne hshare
    exact G.not_both_correct_of_conflict hpartner hi hj hne hshare
  · intro i hi j hj hji hshare
    exact G.score_lt_of_competes_with_retained μ σ hσ hi hj hji hshare
  · intro i h
    exact G.not_isRetained_of_nine_tenths_lt_ratio μ σ hσ i h
  · intro e he f hf hne x hxe
    exact G.retainedEdges_matching μ σ hσ he hf hne x hxe
  · intro hacyclic x
    exact G.retained_components_are_paths μ σ hσ hacyclic x
  · intro storedRunnerUp hstored
    exact G.selectionPass_spec μ σ hσ storedRunnerUp hstored

end Domains.Biology.ComputationalBiology.ScaffoldEdgeSelection
