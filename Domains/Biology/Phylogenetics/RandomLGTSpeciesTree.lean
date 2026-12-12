/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import MathlibExt.Probability.Distributions.PoissonVoid
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Species and gene topologies under random lateral gene transfer

The species tree is a dated binary hierarchy. An edge is named by its descendant clade.
Tracing a sampled leaf backwards switches its ancestral branch at each recipient it encounters.
Cuts of these ancestry paths give the gene splits. Only the sampled taxa and the unoriented
splits, not the transfer history, root, clock, or extinct labels, are visible to an estimator.

Sources: S. Roch and S. Snir, *Recovering the tree-like trend of evolution despite extensive
lateral genetic transfer: A probabilistic analysis*, arXiv:1206.3520, §§2–3,
https://arxiv.org/abs/1206.3520; J. Comput. Biol. 20 (2013), 93–112.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped NNReal ENNReal unitInterval

namespace Domains.Biology.Phylogenetics.RandomLGT

noncomputable section

/-- A species tree with extant labels `0,…,n−1` and extinct labels `n,…,n+m−1`.
Its nodes are a binary hierarchy; elapsed times increase strictly down each branch and
all extant tips are contemporaneous. Every original nonroot edge has positive transfer rate.
The root is at time zero and has at least two descendant leaves.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
structure SpeciesTree (n m : ℕ) where
  /-- Descendant leaf sets of all the vertices.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
  nodes : Finset (Finset ℕ)
  /-- The clades form a full binary hierarchy on the extant and extinct labels together.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  binary : IsBinaryHierarchy (range (n + m)) nodes
  /-- The root is bifurcating, not a single leaf.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  bifurcating : 2 ≤ n + m
  /-- At least one leaf is extant.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  extant_pos : 0 < n
  /-- Elapsed time from the root to each node, read only on the hierarchy.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  time : Finset ℕ → ℝ≥0
  /-- The root has elapsed time zero.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (choice of time origin). -/
  root_time : time (range (n + m)) = 0
  /-- A strict descendant has strictly greater elapsed time than its ancestor.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  increasing : ∀ A ∈ nodes, ∀ B ∈ nodes, A ⊂ B → time B < time A
  /-- All extant tips are at the same time from the root.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  contemporaneous : ∀ i < n, ∀ j < n, time {i} = time {j}
  /-- Transfer rate per unit time, indexed by the clade below the edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  rate : Finset ℕ → ℝ≥0
  /-- Every nonroot clade has strictly positive transfer rate on its incoming edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
  rate_pos : ∀ C ∈ nodes.erase (range (n + m)), 0 < rate C

variable {n m : ℕ}

namespace SpeciesTree

/-- Nonroot clades, one for each original species-tree edge.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
def edges (T : SpeciesTree n m) := T.nodes.erase (range (n + m))

/-- For a nonroot clade `C`, the start of its incoming edge is the greatest elapsed time
among its strict ancestors; the empty supremum is zero.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1 (clade coordinates). -/
def start (T : SpeciesTree n m) (C : Finset ℕ) : ℝ≥0 :=
  (T.nodes.filter fun D => C ⊂ D).sup T.time

/-- The duration of the edge into a nonroot clade is its end time minus its start time.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
def duration (T : SpeciesTree n m) (C : Finset ℕ) : ℝ≥0 := T.time C - T.start C

/-- For a subset `X` of the leaf labels, the minimal connecting subtree uses just the edges
whose descendant clade contains at least one but not every member of `X`.

Sources: Roch and Snir, arXiv:1206.3520, §2.1, tree restriction. -/
def span (T : SpeciesTree n m) (X : Finset ℕ) :=
  T.edges.filter fun C => (X ∩ C).Nonempty ∧ ¬ X ⊆ C

/-- For any original edge, its start time is strictly less than the elapsed time at its
child clade. This uses the strict chronological order on nested distinct clades.

Sources: Roch and Snir, arXiv:1206.3520, Definition 1. -/
theorem start_lt_end (T : SpeciesTree n m) {C : Finset ℕ} (hC : C ∈ T.edges) :
    T.start C < T.time C := by
  obtain ⟨hne, hc⟩ := mem_erase.mp hC
  have hsub := ssubset_of_subset_of_ne (T.binary.2.1 C hc).2 hne
  have hpos := T.increasing C hc _ T.binary.1 hsub
  rw [T.root_time] at hpos
  exact (Finset.sup_lt_iff hpos).mpr fun D hD =>
    T.increasing C hc D (mem_filter.mp hD).1 (mem_filter.mp hD).2

/-- Weight of the minimal subtree joining a set `X` of taxa: sum of the rate times the
original duration on precisely the edges having members of `X` on both sides. For the empty
set or a singleton the sum is zero; for all extant labels this is the extant transfer weight.

Sources: Roch and Snir, arXiv:1206.3520, §2.1 and §3.2, before Lemma 1. -/
def spanWeight (T : SpeciesTree n m) (X : Finset ℕ) : ℝ≥0 :=
  ∑ C ∈ T.span X, T.rate C * T.duration C

/-- Independent Poisson recipient counts on the original branches miss every edge of the
subtree joining `X` with probability `exp (−Λ_X)`, including when no edge separates `X`.
The product uses independent counts of mean rate times duration; it puts no restriction on
counts outside the spanning subtree.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 and proof of Lemma 1. -/
theorem probability_no_recipient_on_span (T : SpeciesTree n m) (X : Finset ℕ) :
    (Measure.pi fun e : T.edges => poissonMeasure (T.rate e * T.duration e))
      {k | ∀ e : T.edges, e.val ∈ T.span X → k e = 0} =
      ENNReal.ofReal (Real.exp (-(T.spanWeight X : ℝ))) := by
  classical
  let s := (T.span X).subtype (· ∈ T.edges)
  have hS : (s.map (Function.Embedding.subtype (· ∈ T.edges))) = T.span X := by
    exact Finset.subtype_map_of_mem (fun _ h => (mem_filter.mp h).1)
  have he : (∑ e ∈ s, ((T.rate e * T.duration e : ℝ≥0) : ℝ)) = T.spanWeight X := by
    unfold spanWeight
    push_cast
    rw [← hS, Finset.sum_map]
    simp
  rw [← he, ← pi_poissonMeasure_zero_on (fun e : T.edges => T.rate e * T.duration e) s]
  congr 1
  ext k
  simp [s]

/-- The bounded-rates conditions with parameters `rRate,rτ,L,D`: each ratio is strictly between
zero and one; the two upper bounds are positive. On all original edges the rate lies in
`[rRate L,L]`. For every nonempty proper extant clade the sum of durations on edges projecting
to it lies in `[rτ D,D]`: the lengths are bounded *after* suppressing degree-two vertices.

Sources: Roch and Snir, arXiv:1206.3520, Definition 4. -/
def BoundedRates (T : SpeciesTree n m) (rRate rτ L D : ℝ≥0) : Prop :=
  0 < rRate ∧ rRate < 1 ∧ 0 < rτ ∧ rτ < 1 ∧ 0 < L ∧ 0 < D ∧
    (∀ C ∈ T.edges, rRate * L ≤ T.rate C ∧ T.rate C ≤ L) ∧
    ∀ A ∈ (T.span (range n)).image (fun C => range n ∩ C),
      let d := ∑ C ∈ T.edges.filter (fun C => range n ∩ C = A), T.duration C
      rτ * D ≤ d ∧ d ≤ D

end SpeciesTree

/-- One realization uses independent counts on the original edges, two independent uniform
numbers per potential event (position and donor), and an independent uniform number for each
extant leaf. The array of event seeds is countable; only as many as indicated by a count are read.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 (uniform-mark coordinates). -/
abbrev GeneSeeds (T : SpeciesTree n m) :=
  (T.edges → ℕ) × ((T.edges × ℕ × Bool → I) × (Fin n → I))

/-- Product law of the primitive draws for one gene: independently on each original edge a
Poisson count of mean rate times duration; all event marks and taxon-sampling marks are iid
uniform on the unit interval and independent of those counts.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3. -/
def SpeciesTree.seedLaw (T : SpeciesTree n m) : Measure (GeneSeeds T) :=
  (Measure.pi fun e : T.edges => poissonMeasure (T.rate e * T.duration e)).prod
    ((Measure.infinitePi fun _ : T.edges × ℕ × Bool => (volume : Measure I)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure I)))

/-- For any four extant labels `X`, the probability of retaining all four and having zero
recipient counts on every edge of their span is `p⁴ exp(−Λ_X)` under the one-gene product law.
Marks choosing positions and donors are unrestricted. Includes zero and unit sampling effort.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3, Lemma 1 and proof of Theorem 1. -/
theorem SpeciesTree.probability_sampled_quartet_miss (T : SpeciesTree n m)
    (X : Finset (Fin n)) (hX : X.card = 4) (p : I) :
    T.seedLaw ({k | ∀ e : T.edges, e.val ∈ T.span (X.image Fin.val) → k e = 0} ×ˢ
      (Set.univ ×ˢ (X : Set (Fin n)).pi (fun _ => Set.Iio p))) =
      ENNReal.ofReal (Real.exp (-(T.spanWeight (X.image Fin.val) : ℝ))) *
        ENNReal.ofReal (p : ℝ) ^ 4 := by
  rw [SpeciesTree.seedLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    Measure.pi_pi_finset, T.probability_no_recipient_on_span]
  simp only [unitInterval.volume_Iio, Finset.prod_const, hX]

/-- A dated directed transfer, recorded as elapsed time, recipient clade, donor clade.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3. -/
abbrev Jump := ℝ≥0 × Finset ℕ × Finset ℕ

open Classical in
/-- At time `t` on recipient edge `A`, eligible donors are the contemporaneous branches.
For `R = some r` the two branches must also share an ancestor dated at least `t−r`.
Branch endpoints are excluded; under the model these have recipient probability zero.

Sources: Roch and Snir, arXiv:1206.3520, §2.1, set of contemporaneous donor locations. -/
def SpeciesTree.donors (T : SpeciesTree n m) (R : Option ℝ≥0) (t : ℝ≥0)
    (A : Finset ℕ) :=
  T.edges.filter fun B => T.start B < t ∧ t < T.time B ∧
    match R with
    | none => True
    | some r => ∃ C ∈ T.nodes, A ⊆ C ∧ B ⊆ C ∧ t ≤ T.time C + r

/-- Transfer list from the edge counts and marks, sorted youngest first. The first mark
interpolates along the edge; the second uniformly indexes the eligible donors for the given
radius. A donor-index endpoint outside the list defaults to the recipient, a null case.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3. -/
def SpeciesTree.jumps (T : SpeciesTree n m) (R : Option ℝ≥0) (z : GeneSeeds T) :
    List Jump :=
  let events : List Jump := T.edges.attach.toList.flatMap fun e =>
    (List.range (z.1 e)).map fun j =>
      let u := z.2.1 (e, j, false)
      let t := T.start e + T.duration e * ⟨(u : ℝ), u.2.1⟩
      let choices := T.donors R t e
      let i := ⌊(choices.card : ℝ) * (z.2.1 (e, j, true) : ℝ)⌋₊
      (t, e.val, choices.toList[i]?.getD e.val)
  events.mergeSort (fun a b => decide (b.1 ≤ a.1))

/-- Every generated jump has a recipient on an original edge with a positive realized
count, and its elapsed time is no greater than the end of that edge. This is independent
of the donor-radius restriction and also holds at the endpoints of the uniform marks.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3, recipient locations. -/
theorem SpeciesTree.recipient_of_jump (T : SpeciesTree n m) (R : Option ℝ≥0) (z : GeneSeeds T)
    (j : Jump) (hj : j ∈ T.jumps R z) :
    ∃ e : T.edges, j.2.1 = e.val ∧ j.1 ≤ T.time e ∧ 0 < z.1 e := by
  simp only [SpeciesTree.jumps, List.mem_mergeSort, List.mem_flatMap, List.mem_map,
    List.mem_range] at hj
  obtain ⟨e, _, k, hk, rfl⟩ := hj
  refine ⟨e, rfl, ?_, Nat.zero_lt_of_lt hk⟩
  have hu : (⟨(z.2.1 (e, k, false) : ℝ), (z.2.1 (e, k, false)).2.1⟩ : ℝ≥0) ≤ 1 :=
    (z.2.1 (e, k, false)).2.2
  calc _ ≤ T.start e + T.duration e * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu bot_le) _
       _ = T.time e := by rw [mul_one, SpeciesTree.duration,
            add_tsub_cancel_of_le (T.start_lt_end e.property).le]

/-- Trace a label `x` back to time `t` through a youngest-first transfer list. At each later
transfer on the current lineage take a representative label of the donor clade; otherwise
keep the current label. The representative is used only to identify ancestral branches.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 (backward ancestry coordinates). -/
def ancestor (t : ℝ≥0) (x : ℕ) (events : List Jump) : ℕ :=
  events.foldl (fun a j =>
    if t < j.1 ∧ a ∈ j.2.1 then j.2.2.toList.headD a else a) x

private theorem ancestor_of_disjoint (t : ℝ≥0) (x : ℕ) (events : List Jump)
    (h : ∀ j ∈ events, t < j.1 → x ∉ j.2.1) : ancestor t x events = x := by
  induction events with
  | nil => rfl
  | cons j js ih =>
    have hj : ¬ (t < j.1 ∧ x ∈ j.2.1) := fun hh => h j (by simp) hh.1 hh.2
    simpa [ancestor, hj] using ih (fun k hk => h k (by simp [hk]))

/-- An unrooted observation consists of the retained leaf labels and the family of both sides
of its nontrivial-in-the-sense-of-nonempty bipartitions (pendant edges included). The root,
branch lengths and extinct labels are not part of the data.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 2–3. -/
abbrev Observation := Finset ℕ × Finset (Finset ℕ)

/-- Restrict every clade to the sampled labels `S`, discard the empty and full restrictions,
and include both each remaining side and its complement relative to `S`.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 1–2 (split coordinates). -/
def splitObservation (S : Finset ℕ) (clades : Finset (Finset ℕ)) : Observation :=
  let sides := (clades.image (S ∩ ·)).filter fun C => C.Nonempty ∧ C ≠ S
  (S, sides ∪ sides.image (S \ ·))

/-- The unrooted extant species topology, obtained by restriction to the first `n` labels,
forgetting the root, and identifying duplicate split sides.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, Problem statement. -/
def SpeciesTree.extantTopology (T : SpeciesTree n m) : Observation :=
  splitObservation (range n) T.nodes

/-- At time `t`, the sampled descendants of edge `C` are those sampled labels whose
backward ancestral representative is in `C`. Jumps `(time,recipient,donor)` are read in the
order supplied, youngest first for a physical transfer history.

Sources: Roch and Snir, arXiv:1206.3520, Definition 3 (backward form of a transfer). -/
def cut (S : Finset ℕ) (events : List (ℝ≥0 × Finset ℕ × Finset ℕ)) (C : Finset ℕ) (t : ℝ≥0) :=
  S.filter fun x => ancestor t x events ∈ C

/-- If every transfer recipient is on an original edge outside the subtree spanning `X` and
no later than that edge's end, the cut of any spanned edge agrees on `X` with its species cut
at every time from the start of that edge onward. All labels in `X` must be sampled. This
also handles transfers above all of `X`, and imposes no restrictions on the donors.

Sources: Roch and Snir, arXiv:1206.3520, proof of Lemma 1; cut formulation derived here. -/
theorem cut_on_span_of_miss (T : SpeciesTree n m) (X S C : Finset ℕ) (hXS : X ⊆ S)
    (hC : C ∈ T.span X) (t : ℝ≥0) (ht : T.start C ≤ t)
    (events : List (ℝ≥0 × Finset ℕ × Finset ℕ))
    (miss : ∀ j ∈ events, j.2.1 ∈ T.edges ∧ j.1 ≤ T.time j.2.1 ∧ j.2.1 ∉ T.span X) :
    X ∩ cut S events C t = X ∩ C := by
  obtain ⟨he, ⟨w, hw⟩, hn⟩ := mem_filter.mp hC
  have hCn := mem_of_mem_erase he
  have fixed (x : ℕ) (hx : x ∈ X) : ancestor t x events = x := by
    apply ancestor_of_disjoint
    intro j hj htime hxA
    obtain ⟨hA, hAend, hm⟩ := miss j hj
    have sub : X ⊆ j.2.1 := by
      by_contra h
      exact hm (mem_filter.mpr ⟨hA, ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩, h⟩)
    have hwC := (mem_inter.mp hw).2
    have hwA := sub (mem_inter.mp hw).1
    obtain h | h | h := T.binary.2.2.2.1 C hCn _ (mem_of_mem_erase hA)
    · have strict : C ⊂ j.2.1 := ssubset_of_subset_of_ne h (fun eq => hn (eq ▸ sub))
      have ha : T.time j.2.1 ≤ T.start C := Finset.le_sup (f := T.time)
        (mem_filter.mpr ⟨mem_of_mem_erase hA, strict⟩)
      exact (not_lt_of_ge (hAend.trans (ha.trans ht))) htime
    · exact hn (sub.trans h)
    · exact disjoint_left.mp h hwC hwA
  ext x
  by_cases hx : x ∈ X
  · simp [cut, hx, hXS hx, fixed x hx]
  · simp [hx]

open Classical in
/-- For sampled labels `S` and a youngest-first history of transfers, take every cut inside
an original species edge, then retain the distinct unoriented splits on `S`.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 2–3 (ancestral cut coordinates). -/
def observed (T : SpeciesTree n m) (S : Finset ℕ) (events : List Jump) : Observation :=
  splitObservation S (S.powerset.filter fun B => ∃ C ∈ T.edges, ∃ t : ℝ≥0,
    T.start C < t ∧ t < T.time C ∧ B = cut S events C t)

/-- For one gene, keep each extant taxon independently with sampling probability `p`.
Conditional on each branch's Poisson count, its positions are independently uniform in its
length. At a recipient choose uniformly from the contemporaneous branches: unrestricted for
`R = none`, or with common ancestor at most `r` time units back for `R = some r` (`r > 0` in
the model). Reading the transfers from youngest to oldest traces ancestry from recipient to
donor. The returned unoriented splits are the cuts of these paths on the sampled taxa.
Endpoints of the uniform draws and coincident event times have probability zero.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 1–3; backward ancestry description of
chronological prune-and-regraft derived here. -/
def SpeciesTree.gene (T : SpeciesTree n m) (R : Option ℝ≥0) (p : I) (z : GeneSeeds T) :
    Observation :=
  let S := (univ.filter fun i : Fin n => z.2.2 i < p).image Fin.val
  observed T S (T.jumps R z)

/-- Take any edge `C` separating the labels in `X`. If all of `X` are sampled and every
recipient count on their span is zero, the generated gene displays a split with exactly the
same trace on `X` as `C`. Transfers above all of `X` or entirely outside it are allowed, and
the donor radius is arbitrary. For two taxa on each side, the corresponding two-versus-two
split is therefore present; this assertion does not exclude other splits.

Sources: Roch and Snir, arXiv:1206.3520, proof of Lemma 1 (split-presence implication). -/
theorem SpeciesTree.split_survives_of_miss (T : SpeciesTree n m) (R : Option ℝ≥0) (p : I)
    (z : GeneSeeds T) {X C : Finset ℕ} (hC : C ∈ T.span X) (hX : X ⊆ (T.gene R p z).1)
    (miss : ∀ e : T.edges, e.val ∈ T.span X → z.1 e = 0) :
    ∃ B ∈ (T.gene R p z).2, X ∩ B = X ∩ C := by
  classical
  let S := (univ.filter fun i : Fin n => z.2.2 i < p).image Fin.val
  change X ⊆ S at hX
  obtain ⟨hc, hnon, hnot⟩ := mem_filter.mp hC
  obtain ⟨t, ht, ht'⟩ := exists_between (T.start_lt_end hc)
  let B := cut S (T.jumps R z) C t
  have agree : X ∩ B = X ∩ C := cut_on_span_of_miss T X S C hX hC t ht.le _ (by
    intro j hj
    obtain ⟨e, he, htime, positive⟩ := T.recipient_of_jump R z j hj
    exact ⟨he ▸ e.property, he ▸ htime, fun hs => positive.ne' (miss e (he ▸ hs))⟩)
  have bsub : B ⊆ S := filter_subset _ _
  have bnon : B.Nonempty := (agree ▸ hnon : (X ∩ B).Nonempty).mono inter_subset_right
  have bproper : B ≠ S := by
    rintro eq
    apply hnot
    rw [eq, inter_eq_left.mpr hX] at agree
    exact inter_eq_left.mp agree.symm
  let clades := S.powerset.filter fun D => ∃ E ∈ T.edges, ∃ u : ℝ≥0,
    T.start E < u ∧ u < T.time E ∧ D = cut S (T.jumps R z) E u
  have hb : B ∈ clades := mem_filter.mpr ⟨mem_powerset.mpr bsub, C, hc, t, ht, ht', rfl⟩
  refine ⟨B, ?_, agree⟩
  change B ∈ (splitObservation S clades).2
  exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨B, hb, inter_eq_right.mpr bsub⟩,
    bnon, bproper⟩)

/-- For any species edge `C` separating four extant labels `X`, the seed measure of the event
that all four are sampled and *some* observed gene split has the same trace on `X` as `C` is
at least `p⁴ exp(−Λ_X)`, at any donor radius and sampling effort `p`. This is a split-presence
bound, not equality of quartet topologies: it does not assert that the generated observation
displays a unique resolution. No bounded-rates or Yule assumption is needed.

Sources: Roch and Snir, arXiv:1206.3520, proof of Lemma 1 and §3.3.1 (split-presence bound). -/
theorem SpeciesTree.probability_sampled_split_ge (T : SpeciesTree n m) (R : Option ℝ≥0)
    (p : I) (q : Finset (Fin n)) (hq : q.card = 4) {C : Finset ℕ}
    (hC : C ∈ T.span (q.image Fin.val)) :
    ENNReal.ofReal (Real.exp (-(T.spanWeight (q.image Fin.val) : ℝ))) *
        ENNReal.ofReal (p : ℝ) ^ 4 ≤ T.seedLaw {z | q.image Fin.val ⊆ (T.gene R p z).1 ∧
          ∃ B ∈ (T.gene R p z).2, q.image Fin.val ∩ B = q.image Fin.val ∩ C} := by
  rw [← T.probability_sampled_quartet_miss q hq p]
  apply measure_mono
  intro z hz
  have cover : q.image Fin.val ⊆ (T.gene R p z).1 := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hz.2.2 i hi⟩, rfl⟩
  exact ⟨cover, T.split_survives_of_miss R p z hC cover hz.1⟩

/-- An observed split displays a proposed resolution on `X` when its trace on `X` is one
of the sides in the resolution. For a quartet use a four-element subset of the retained taxa
and a two-versus-two resolution of that subset.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, quartet splits. -/
def displays (G : Observation) (X : Finset ℕ) (ρ : Finset (Finset ℕ)) : Bool :=
  decide ((G.2.filter fun C => X ∩ C ∈ ρ).Nonempty)

open Classical in
/-- Among the `N` gene topologies, the frequency of a resolution `ρ` on `X` is the count of
covering genes inducing `ρ` divided by the count of genes containing `X`. It is zero when no
gene contains `X`. On a four-set `X`, evaluate this at the three resolutions of `X`.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2. -/
def quartetFrequency {N : ℕ} (genes : Fin N → Observation) (X : Finset ℕ)
    (ρ : Finset (Finset ℕ)) : ℝ :=
  let covered := univ.filter fun i => X ⊆ (genes i).1
  ((covered.filter fun i => displays (genes i) X ρ).card : ℝ) / covered.card

/-- Reindex a sample's quartet frequency by the type of extant labels `Fin n`: forget the
index bounds on the quartet and on each of its two sides before counting observations.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2 (label coordinates). -/
def voteScore {N n : ℕ} (genes : Fin N → Observation) (X : Finset (Fin n))
    (ρ : Finset (Finset (Fin n))) : ℝ :=
  quartetFrequency genes (X.image Fin.val) (ρ.image fun A => A.image Fin.val)

/-- The observation represented by a candidate unrooted binary species tree on the first
`n` labels: all of those labels and both sides of each edge split, with their original labels.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Definition 5 (split coordinates). -/
def treeObservation (S : UnrootedBinaryTree (Fin n)) : Observation :=
  (range n, (edgeSplits S).image fun A => A.image Fin.val)

/-- With one extant taxon, return that label and no split sides; no graph with a single
labeled degree-one leaf is required. For `n ≥ 2` and a choice of one resolution per four-set,
take the split systems of all binary `n`-taxon trees displaying the choices. An empty set
means incompatibility. A species tree always has at least one extant taxon.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Definition 5 and Figure 2;
singleton boundary convention derived here. -/
def compatibleOutputs (pick : Finset (Fin n) → Finset (Finset (Fin n))) : Set Observation :=
  if n = 1 then {(range n, ∅)}
  else {out | ∃ U : UnrootedBinaryTree (Fin n), treeObservation U = out ∧
    ∀ q ∈ quartets, Induces U q (pick q)}

/-- Failure of QuartetPlurality on `N` independent gene topologies: for some choice of a
maximum-frequency resolution on every four-set, the set of compatible binary-tree topologies
is not the singleton containing the extant species topology. This counts aborted reconstructions
and incorrect resolutions of ties; success therefore does not depend on tie-breaking. Each
gene uses the indicated radius (`none` for unrestricted) and sampling probability `p`.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2 and proof of Theorem 1. -/
def SpeciesTree.failure (T : SpeciesTree n m) (N : ℕ) (R : Option ℝ≥0) (p : I) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin N => T.seedLaw) {z |
    let f := voteScore (n := n) (fun i => T.gene R p (z i))
    ∃ pick, (∀ q ∈ quartets, pick q ∈ resolutions q ∧
      ∀ alt ∈ resolutions q, f q alt ≤ f q (pick q)) ∧
      compatibleOutputs pick ≠ {T.extantTopology}}

/-- With a single extant taxon, every gene sample gives the unique one-label output with
no split sides. QuartetPlurality failure is zero for every sample size, donor radius and
sampling probability, regardless of the extinct lineages.

Sources: Roch and Snir, arXiv:1206.3520, Definitions 1–3 and §3.1; singleton case derived here. -/
theorem SpeciesTree.failure_one (T : SpeciesTree 1 m) (N : ℕ) (R : Option ℝ≥0) (p : I) :
    T.failure N R p = 0 := by
  classical
  have empty : ((T.nodes.image (range 1 ∩ ·)).filter fun C => C.Nonempty ∧ C ≠ range 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨ha, hn, hne⟩ := mem_filter.mp hA
    obtain ⟨C, _, rfl⟩ := mem_image.mp ha
    exact hne (eq_of_subset_of_card_le inter_subset_left (by simpa using hn.card_pos))
  have topo : T.extantTopology = (range 1, ∅) := by
    simp only [SpeciesTree.extantTopology, splitObservation, empty, image_empty, union_empty]
  simp [SpeciesTree.failure, compatibleOutputs, topo]

/-- Inner probability of a reconstruction error for an estimator given only the `N` independent,
unrooted gene observations (unrestricted donors, taxon sampling probability `p`). It is one
minus the outer probability of success. A lower bound thus certifies error without assuming
that the seed event is measurable. The true extant split system is used only for evaluation.

Sources: Roch and Snir, arXiv:1206.3520, §2.2 and Theorem 2; inner-probability formulation. -/
def SpeciesTree.estimationError (T : SpeciesTree n m) {N : ℕ} (p : I)
    (estimate : (Fin N → Observation) → Observation) : ℝ≥0∞ :=
  1 - (Measure.pi fun _ : Fin N => T.seedLaw) {z |
    estimate (fun i => T.gene none p (z i)) = T.extantTopology}

/-- For an estimator on `N` independent, unrooted gene observations with unrestricted donors
and sampling probability `p`, if its success event is measurable, its inner error probability
equals the measure of the event that its answer differs from the true extant split system.

Sources: Roch and Snir, arXiv:1206.3520, §2.2 and Theorem 2; complement identity derived here. -/
theorem SpeciesTree.estimationError_eq_of_measurable (T : SpeciesTree n m) {N : ℕ} (p : I)
    (estimate : (Fin N → Observation) → Observation)
    (hs : MeasurableSet {z : Fin N → GeneSeeds T |
      estimate (fun i => T.gene none p (z i)) = T.extantTopology}) :
    T.estimationError p estimate = (Measure.pi fun _ : Fin N => T.seedLaw) {z |
      estimate (fun i => T.gene none p (z i)) ≠ T.extantTopology} := by
  let : IsProbabilityMeasure T.seedLaw := by unfold SpeciesTree.seedLaw; infer_instance
  exact (prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin N => T.seedLaw) hs).symm

/-- With `k > 0` choices, subdivide the unit interval into `k` equal pieces and return the
index of the piece containing `u`; the right endpoint is assigned to the last piece.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, uniform lineage choice; encoding derived here. -/
def pickIndex (k : ℕ) (u : I) := min (k - 1) ⌊(k : ℝ) * (u : ℝ)⌋₊

/-- For positive birth rate `ν`, `k > 0` lineages and uniform `u`, the exponential waiting
time is `−log u/(kν)` for `u > 0`; the null input `u = 0` is assigned zero.

Sources: Roch and Snir, arXiv:1206.3520, proof of Lemma 4; inverse-transform encoding. -/
def waitTime (ν : ℝ≥0) (k : ℕ) (u : I) : ℝ≥0 :=
  (-Real.log (u : ℝ) / (k * (ν : ℝ))).toNNReal

/-- Forward pure-birth geometry at `n ≥ 2` extant species. Starting with two lineages at
time zero, the wait with `k` lineages has exponential rate `kν` for `ν > 0`; at the next birth
a uniform lineage splits. Its continuing daughter retains its old index and its other daughter
gets the next unused index. Stop just before the `(n+1)`st lineage is added, retaining the last
waiting time. Independently shuffle the final labels uniformly. The list gives the clade and
elapsed time of each vertex, including the contemporaneous tips. The three uniform marks per
step, in order, drive waiting time, splitting lineage and label permutation.

Sources: Roch and Snir, arXiv:1206.3520, §2.2 (Yule process) and proof of Lemma 4;
explicit labeling convention derived here. -/
def yuleGeometry (n : ℕ) (ν : ℝ≥0) (u : ℕ → I) : List (Finset ℕ × ℝ≥0) :=
  let init : ℝ≥0 × List (Finset ℕ × ℝ≥0) := (0, [({0, 1}, 0)])
  let state := (List.range (n - 2)).foldl (fun acc i =>
    let k := i + 2
    let t := acc.1 + waitTime ν k (u (3 * i))
    let j := pickIndex k (u (3 * i + 1))
    (t, (({j, k} : Finset ℕ), t) :: acc.2.map (fun a =>
      (if j ∈ a.1 then insert k a.1 else a.1, a.2)))) init
  let stop := state.1 + waitTime ν n (u (3 * (n - 2)))
  let π := (List.range n).foldl (fun (alt : ℕ ≃ ℕ) i =>
    alt.trans (Equiv.swap i (pickIndex (i + 1) (u (3 * i + 2))))) (Equiv.refl ℕ)
  (state.2 ++ (List.range n).map (fun i => (({i} : Finset ℕ), stop))).map
    (fun a => (a.1.image π, a.2))

/-- The probability (over a Yule species tree with positive birth rate `ν`) of geometries
that admit a dated species tree, and on which *every* assignment of transfer rates between
`rRate L` and `L`, for some `L > 0`, satisfying the extant weight budget `b`, has conditional
QuartetPlurality failure probability at most `ε` for `N` genes, radius `R` and sampling `p`.
There are no extinct lineages; the probability over genes is inside the one over trees. Use
one minus the outer probability of the bad geometries, so a lower bound certifies inner mass.

Sources: Roch and Snir, arXiv:1206.3520, §2.2, Theorems 3–4. -/
def yuleGoodProbability (n N : ℕ) (ν rRate : ℝ≥0) (R : Option ℝ≥0) (p : I) (b ε : ℝ) : ℝ≥0∞ :=
  let good : Set (ℕ → I) := {u |
    let g := yuleGeometry n ν u
    let realizes := fun (T : SpeciesTree n 0) =>
      T.nodes = (g.map Prod.fst).toFinset ∧ ∀ a ∈ g, T.time a.1 = a.2
    (∃ T, realizes T) ∧ ∀ (T : SpeciesTree n 0), realizes T →
      (∃ L : ℝ≥0, 0 < L ∧ ∀ C ∈ T.edges, rRate * L ≤ T.rate C ∧ T.rate C ≤ L) →
      (T.spanWeight (range n) : ℝ) ≤ b → T.failure N R p ≤ ENNReal.ofReal ε}
  1 - (Measure.infinitePi fun _ : ℕ => (volume : Measure I)) goodᶜ

/-- On a nonempty finite taxon type, suppose each chosen quartet resolution maximizes its
score among the resolutions of that four-set (with any tie-breaking). If each species
resolution strictly outscores its competitors, then the choices are compatible with the
species tree and every binary tree displaying all choices is label-preservingly isomorphic
to the species tree. No absolute-majority assumption is necessary.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Definition 5 and Figure 2; the
tie-independent formulation is derived here. -/
theorem recover_of_quartet_plurality {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (S : UnrootedBinaryTree X) (f : Finset X → Finset (Finset X) → ℝ)
    (choose : Finset X → Finset (Finset X))
    (hchoose : ∀ q ∈ quartets, choose q ∈ resolutions q ∧
      ∀ ρ ∈ resolutions q, f q ρ ≤ f q (choose q)) (hS : IsStrictPlurality f S) :
    (∀ q ∈ quartets, Induces S q (choose q)) ∧
      ∀ T : UnrootedBinaryTree X, (∀ q ∈ quartets, Induces T q (choose q)) → T.Iso S := by
  have good : ∀ q ∈ quartets, Induces S q (choose q) := by
    intro q hq
    obtain ⟨ρ, hr, hs⟩ := exists_induces S hq
    by_contra bad
    exact (not_lt_of_ge ((hchoose q hq).2 ρ hr))
      (hS q hq ρ hr _ (hchoose q hq).1 hs bad)
  refine ⟨good, fun T hT => iso_of_induces_iff fun q hq ρ hr => ?_⟩
  have hc := (hchoose q hq).1
  constructor
  · intro h
    rw [induces_unique T hq hr hc h (hT q hq)]
    exact good q hq
  · intro h
    rw [induces_unique S hq hr hc h (good q hq)]
    exact hT q hq

/-- For `n ≥ 2` taxa, let each picked resolution maximize the observed frequency
for that four-set and assume the resolution of a binary tree `S` is a strict plurality on
each four-set. Then the actual compatibility step has exactly one output: the split system
of `S`, independent of tie-breaking or how its internal vertices are named.

Sources: Roch and Snir, arXiv:1206.3520, §3.1, Figure 2; split-system form derived here. -/
theorem compatibleOutputs_eq_singleton (hn : 2 ≤ n) {N : ℕ}
    (genes : Fin N → Observation) (S : UnrootedBinaryTree (Fin n))
    (pick : Finset (Fin n) → Finset (Finset (Fin n)))
    (h : ∀ q ∈ quartets, pick q ∈ resolutions q ∧
      ∀ ρ ∈ resolutions q, voteScore genes q ρ ≤ voteScore genes q (pick q))
    (hS : IsStrictPlurality (voteScore genes) S) :
    compatibleOutputs pick = {treeObservation S} := by
  let a : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨a⟩
  obtain ⟨good, unique⟩ := recover_of_quartet_plurality S _ pick h hS
  rw [compatibleOutputs, ite_eq_right (show n ≠ 1 by omega)]
  ext out
  constructor
  · rintro ⟨V, rfl, hV⟩
    have he : edgeSplits V = edgeSplits S := by
      rw [← splitSet_eq_edgeSplits V a, ← splitSet_eq_edgeSplits S a]
      simp only [splitSet, clusterSet_eq_of_iso (unique V hV) a]
    simp only [Set.mem_singleton_iff, treeObservation, he]
  · rintro rfl
    exact ⟨S, rfl, good⟩

end

end Domains.Biology.Phylogenetics.RandomLGT
