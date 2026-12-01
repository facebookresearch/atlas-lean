/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the following files in `openai/math`, at revision
3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/ComparatorChallenges/CriticalPercolation.lean`, lines 8–48:
  labelled incidence, automorphisms, simple connectivity, and the existence threshold.
* `lean/ComparatorChallenges/BenjaminiSchramm.lean`, lines 12–88 and 99–176:
  the boundary, open steps and clusters, thresholds, operator kernel and norm,
  common uniform labels, and graph distances.
* `lean/ComparatorChallenges/CayleyPercolation.lean`, lines 14–66:
  the labelled model conventions, Cayley labels, and the right Følner condition.

Authors: OpenAI (project attribution). No separate copyright holder is named in the sources.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.SetBernoulli
public import MathlibExt.GroupTheory.AmenableGroup

/-!
# Independent bond percolation with separate edge labels

A configuration is a subset of the label type `E`, with law
`ProbabilityTheory.setBernoulli (Set.univ : Set E) p`. A loop still has a label, and parallel
labels are separate Bernoulli coordinates. Only the projection to a simple connectivity graph
forgets loops and identifies parallel endpoints. `BondGraph.reachable_iff_openSteps` relates the
simple graph to finite sequences of retained steps, including the empty sequence.

The law is evaluated as outer mass unless the event is known to be measurable. The existence
threshold uses positive outer mass, and the two-point kernel uses the real-valued outer mass of
connection. They have the usual probability interpretation for measurable events. The uniqueness
threshold instead uses mass zero of the complement, so it asserts almost-sure uniqueness without
requiring a measurability hypothesis. No event measurability theorem, identification of the uniform
coupling's marginals with the bond law, or phase-transition theorem is asserted here.

## References

* I. Benjamini and O. Schramm, *Percolation beyond ℤᵈ, many questions and a few answers*,
  Electron. Commun. Probab. **1** (1996), 71–82, §2: the existence and uniqueness thresholds
  and finite-set vertex expansion. <https://doi.org/10.1214/ECP.v1-978>
* T. Hutchcroft, *Percolation on hyperbolic graphs*, Geom. Funct. Anal. **29** (2019), 766–810:
  the two-point matrix and its `ℓ²` boundedness threshold.
  <https://doi.org/10.1007/s00039-019-00498-0>
* E. Følner, *On groups with full Banach mean value*, Math. Scand. **3** (1955), 243–254:
  the Følner criterion for amenability. <https://doi.org/10.7146/math.scand.a-10442>

Adapted formalizations:

* OpenAI, [CriticalPercolation.lean, lines 8–48][critical].
* OpenAI, [BenjaminiSchramm.lean, lines 12–88][bs-model] and [99–176][bs-geometry].
* OpenAI, [CayleyPercolation.lean, lines 14–66][cayley].

[critical]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalPercolation.lean#L8-L48
[bs-model]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.lean#L12-L88
[bs-geometry]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.lean#L99-L176
[cayley]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CayleyPercolation.lean#L14-L66
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.LabelledBondPercolation

/-- An undirected graph with a separate type of bond labels. A diagonal endpoint pair is a loop;
labels with the same endpoint pair need not be equal. -/
structure BondGraph (V E : Type*) where
  /-- The unordered pair of endpoints of a bond label. -/
  ends : E → Sym2 V

/-- The common-label law: each bond label gets an independent uniform draw in `[0, 1]`. -/
noncomputable def uniformLabelLaw (E : Type*) : Measure (E → unitInterval) :=
  Measure.infinitePi (fun _ : E ↦ (volume : Measure unitInterval))

/-- In a fixed draw of the common labels, retain exactly those bonds whose draw is at most `p`. -/
def retainedLabels {E : Type*} (labels : E → unitInterval) (p : unitInterval) : Set E :=
  {e | labels e ≤ p}

lemma retainedLabels_mono {E : Type*} (labels : E → unitInterval) :
    Monotone (retainedLabels labels) := by
  intro p q hpq e he
  exact le_trans he hpq

/-- The complex sequence space used for the two-point kernel. -/
noncomputable abbrev ComplexL2 (V : Type*) := lp (fun _ : V ↦ ℂ) 2

namespace BondGraph

variable {V E : Type*} (G : BondGraph V E)

/-- The labels incident to `x`, counting each loop at `x` once and keeping parallel labels
separate. -/
def incidentLabels (x : V) : Set E := {e | x ∈ G.ends e}

/-- Each vertex is incident to finitely many labels, not merely finitely many neighbors. -/
def LocallyFinite : Prop := ∀ x, (G.incidentLabels x).Finite

/-- An automorphism permutes both vertices and labels and commutes with the endpoint map. -/
structure Aut where
  /-- The permutation of vertices. -/
  vertex : V ≃ V
  /-- The permutation of bond labels. -/
  edge : E ≃ E
  /-- The endpoints of the image label are the images of the original endpoints. -/
  preserves : ∀ e, G.ends (edge e) = Sym2.map vertex (G.ends e)

/-- There is a finite set of vertex orbit representatives for automorphisms that permute vertices
and labels while preserving incidence. -/
def QuasiTransitive : Prop :=
  ∃ S : Finset V, ∀ x : V, ∃ y ∈ S, ∃ a : G.Aut, a.vertex y = x

/-- A single step supported by a retained label. This relation includes retained loop steps. -/
def OpenStep (ω : Set E) (x y : V) : Prop := ∃ e ∈ ω, G.ends e = s(x, y)

/-- The simple connectivity graph of the configuration: distinct vertices are joined when at
least one retained label joins them. No labels are removed from the configuration itself. -/
def openGraph (ω : Set E) : SimpleGraph V := SimpleGraph.fromEdgeSet (G.ends '' ω)

/-- The ambient simple graph, with all labels retained. -/
def fullGraph : SimpleGraph V := G.openGraph Set.univ

lemma openGraph_adj (ω : Set E) (x y : V) :
    (G.openGraph ω).Adj x y ↔ x ≠ y ∧ G.OpenStep ω x y := by
  rw [openGraph, SimpleGraph.fromEdgeSet_adj]
  exact and_comm

/-- A finite sequence of retained steps, allowing length zero and loop steps, connects exactly
those vertices that are reachable in the loopless simple projection. -/
lemma reachable_iff_openSteps (ω : Set E) (x y : V) :
    (G.openGraph ω).Reachable x y ↔ Relation.ReflTransGen (G.OpenStep ω) x y := by
  change (SimpleGraph.fromEdgeSet (G.ends '' ω)).Reachable x y ↔
    Relation.ReflTransGen (Sym2.ToRel (G.ends '' ω)) x y
  rw [SimpleGraph.reachable_fromEdgeSet_eq_reflTransGen_toRel]

/-- Removing all retained loop labels has no effect on the simple graph, hence no effect on
reachability. -/
lemma openGraph_removeLoops (ω : Set E) :
    G.openGraph {e ∈ ω | ¬ (G.ends e).IsDiag} = G.openGraph ω := by
  ext x y
  simp only [openGraph_adj, OpenStep, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hne, e, he, hend⟩
    exact ⟨hne, e, he.1, hend⟩
  · rintro ⟨hne, e, he, hend⟩
    have hnotLoop : ¬ (G.ends e).IsDiag := by
      simpa only [hend, Sym2.mk_isDiag_iff] using hne
    exact ⟨hne, e, ⟨he, hnotLoop⟩, hend⟩

lemma openGraph_mono : Monotone G.openGraph := by
  intro ω ω' h
  rw [SimpleGraph.le_iff_adj]
  intro x y hxy
  obtain ⟨hne, e, he, hend⟩ := (G.openGraph_adj ω x y).mp hxy
  exact (G.openGraph_adj ω' x y).mpr ⟨hne, e, h he, hend⟩

/-- The cluster of `x` consists of the vertices reachable from `x` using retained bonds. -/
def cluster (ω : Set E) (x : V) : Set V := {y | (G.openGraph ω).Reachable x y}

@[simp] lemma self_mem_cluster (ω : Set E) (x : V) : x ∈ G.cluster ω x :=
  SimpleGraph.Reachable.refl x

lemma cluster_mono (x : V) : Monotone (fun ω ↦ G.cluster ω x) := by
  intro ω ω' h y hy
  exact SimpleGraph.Reachable.mono (G.openGraph_mono h) hy

/-- The open cluster at a fixed vertex grows with the parameter in the common-label coupling. -/
lemma cluster_retainedLabels_mono (labels : E → unitInterval) (x : V) :
    Monotone (fun p ↦ G.cluster (retainedLabels labels p) x) :=
  (G.cluster_mono x).comp (retainedLabels_mono labels)

/-- The set of infinite cluster vertex sets, so changing representatives does not add a second
cluster. -/
def infiniteClusters (ω : Set E) : Set (Set V) :=
  {C | C.Infinite ∧ ∃ x : V, C = G.cluster ω x}

/-- The root-free existence event: at least one cluster is infinite. -/
def percolates : Set (Set E) := {ω | (G.infiniteClusters ω).Nonempty}

/-- The event that there is exactly one infinite cluster as a set of vertices. -/
def uniqueInfiniteCluster : Set (Set E) := {ω | ∃! C, C ∈ G.infiniteClusters ω}

/-- The infimum in `[0, 1]` of parameters giving positive outer mass to the existence event.
For a measurable event this is positive probability. -/
noncomputable def pc : unitInterval :=
  sInf {p | 0 < setBernoulli (Set.univ : Set E) p G.percolates}

/-- The infimum in `[0, 1]` of parameters with almost-sure uniqueness, expressed by zero outer
mass of the nonuniqueness event. This does not require the event to be measurable. -/
noncomputable def pu : unitInterval :=
  sInf {p | setBernoulli (Set.univ : Set E) p (G.uniqueInfiniteCluster)ᶜ = 0}

/-- The real-valued outer mass of the connection event at `(x, y)`. This is the connection
probability when the event is measurable. -/
noncomputable def twoPoint (p : unitInterval) (x y : V) : ℝ :=
  (setBernoulli (Set.univ : Set E) p {ω | y ∈ G.cluster ω x}).toReal

/-- A continuous complex linear operator has the two-point kernel if its value on the unit
vector at each `y` has coordinate `x` equal to `twoPoint p x y`: the connection outer mass,
which is the connection probability for measurable events. -/
def HasKernel (p : unitInterval) (T : ComplexL2 V →L[ℂ] ComplexL2 V) : Prop := by
  classical
  exact ∀ x y, (T (lp.single 2 y (1 : ℂ))) x = (G.twoPoint p x y : ℂ)

/-- The two-point kernel criterion can be used with the caller's equality decision procedure. -/
lemma hasKernel_iff [d : DecidableEq V] (p : unitInterval)
    (T : ComplexL2 V →L[ℂ] ComplexL2 V) :
    G.HasKernel p T ↔ ∀ x y, (T (lp.single 2 y (1 : ℂ))) x = (G.twoPoint p x y : ℂ) := by
  have hd : (fun a b : V ↦ Classical.propDecidable (a = b)) = d := Subsingleton.elim _ _
  unfold HasKernel
  rw [hd]

/-- The two-point kernel is realized by a bounded operator on complex `ℓ²(V)`. -/
def OperatorBounded (p : unitInterval) : Prop :=
  ∃ T : ComplexL2 V →L[ℂ] ComplexL2 V, G.HasKernel p T

/-- The infimum of the extended nonnegative norms of the operators realizing the kernel. The
infimum is `⊤` if no such operator exists. -/
noncomputable def operatorNorm (p : unitInterval) : ℝ≥0∞ :=
  sInf {r | ∃ T : ComplexL2 V →L[ℂ] ComplexL2 V, G.HasKernel p T ∧ r = ENNReal.ofReal ‖T‖}

lemma operatorNorm_eq_top_of_not_bounded (p : unitInterval) (h : ¬ G.OperatorBounded p) :
    G.operatorNorm p = ⊤ := by
  have hempty : {r : ℝ≥0∞ | ∃ T : ComplexL2 V →L[ℂ] ComplexL2 V,
      G.HasKernel p T ∧ r = ENNReal.ofReal ‖T‖} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨T, hT, -⟩
    exact h ⟨T, hT⟩
  rw [operatorNorm, hempty, sInf_empty]

/-- The supremum in `[0, 1]` of parameters with a bounded realization of the two-point kernel. -/
noncomputable def p₂ : unitInterval := sSup {p | G.OperatorBounded p}

/-- The outside neighbors of a finite vertex set in the full graph. -/
def vertexBoundary (A : Finset V) : Set V :=
  {y | y ∉ A ∧ ∃ x ∈ A, G.fullGraph.Adj x y}

/-- Local finiteness of the labels implies finiteness of every finite-set vertex boundary. -/
lemma finite_vertexBoundary (hG : G.LocallyFinite) (A : Finset V) :
    (G.vertexBoundary A).Finite := by
  classical
  have hfinite : (⋃ x ∈ (A : Set V), ⋃ e ∈ G.incidentLabels x,
      ((G.ends e).toFinset : Set V)).Finite :=
    A.finite_toSet.biUnion fun x _ ↦
      (hG x).biUnion fun e _ ↦ (G.ends e).toFinset.finite_toSet
  apply hfinite.subset
  rintro y ⟨-, x, hx, hxy⟩
  obtain ⟨-, e, -, hend⟩ := (G.openGraph_adj Set.univ x y).mp hxy
  have hxe : e ∈ G.incidentLabels x := by
    change x ∈ G.ends e
    rw [hend]
    exact Sym2.mem_mk_left x y
  have hye : y ∈ G.ends e := by
    rw [hend]
    exact Sym2.mem_mk_right x y
  exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, Set.mem_iUnion.2 ⟨e,
    Set.mem_iUnion.2 ⟨hxe, Sym2.mem_toFinset.mpr hye⟩⟩⟩⟩

/-- The infimum of `Set.ncard` boundary size divided by vertex-set size over finite nonempty
sets. For locally finite labelled graphs this is the ordinary boundary-to-volume infimum.
In general an infinite boundary contributes a ratio of zero by the convention for `Set.ncard`. -/
noncomputable def vertexExpansion : ℝ :=
  sInf {r | ∃ A : Finset V, A.Nonempty ∧ r = (G.vertexBoundary A).ncard / (A.card : ℝ)}

/-- The intrinsic distance is the simple open graph distance. Like `SimpleGraph.dist`, it has
value zero on unreachable pairs; use `SimpleGraph.edist` for infinity on those pairs. -/
noncomputable def intrinsicDistance (ω : Set E) (x y : V) : ℕ := (G.openGraph ω).dist x y

/-- The ambient distance is the simple graph distance when all labels are retained, with the
same convention on unreachable pairs as `SimpleGraph.dist`. -/
noncomputable def ambientDistance (x y : V) : ℕ := G.fullGraph.dist x y

end BondGraph

/-- Cayley labels are the distinct unordered pairs obtained by right multiplication by a
generator. The identity generator, if included, contributes one diagonal label at every vertex;
nonidentity generators contribute no diagonal labels. -/
def CayleyLabel {Γ : Type*} [Group Γ] (S : Finset Γ) :=
  {e : Sym2 Γ // ∃ x : Γ, ∃ g ∈ S, e = s(x, x * g)}

/-- The labelled Cayley graph, using the unordered pair itself as the bond label. -/
def cayley {Γ : Type*} [Group Γ] (S : Finset Γ) : BondGraph Γ (CayleyLabel S) :=
  ⟨Subtype.val⟩

lemma cayley_existsUnique_label {Γ : Type*} [Group Γ] (S : Finset Γ) (x g : Γ) (hg : g ∈ S) :
    ∃! e : CayleyLabel S, (cayley S).ends e = s(x, x * g) := by
  refine ⟨⟨s(x, x * g), ⟨x, g, hg, rfl⟩⟩, rfl, ?_⟩
  intro e he
  exact Subtype.ext he

/-- A diagonal label at a given vertex exists exactly when the identity is a generator. -/
lemma cayley_hasLoop_iff {Γ : Type*} [Group Γ] (S : Finset Γ) (x : Γ) :
    (∃ e : CayleyLabel S, (cayley S).ends e = s(x, x)) ↔ 1 ∈ S := by
  constructor
  · rintro ⟨e, he⟩
    change e.val = s(x, x) at he
    rcases e.property with ⟨a, g, hg, hag⟩
    have hdiag : e.val.IsDiag := by simp [he]
    have ha : a = a * g := by simpa only [hag, Sym2.mk_isDiag_iff] using hdiag
    have hg1 : g = 1 := mul_left_cancel (ha.symm.trans (mul_one a).symm)
    simpa only [hg1] using hg
  · intro h
    exact ⟨⟨s(x, x), ⟨x, 1, h, by simp⟩⟩, rfl⟩

/-- With all labels retained, the simple projection is Mathlib's right-multiplication Cayley
 graph, including when the generator set contains the identity. -/
lemma cayley_fullGraph {Γ : Type*} [Group Γ] (S : Finset Γ) :
    (cayley S).fullGraph = SimpleGraph.mulCayley (S : Set Γ) := by
  ext x y
  rw [BondGraph.fullGraph, BondGraph.openGraph_adj, SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨hne, e, -, he⟩
    change e.val = s(x, y) at he
    rcases e.property with ⟨a, g, hg, hag⟩
    refine ⟨hne, g, hg, ?_⟩
    rcases Sym2.eq_iff.mp (he.symm.trans hag) with ⟨hxa, hyg⟩ | ⟨hxg, hya⟩
    · exact Or.inl (by simpa only [hxa] using hyg.symm)
    · exact Or.inr (by simpa only [hya] using hxg)
  · rintro ⟨hne, g, hg, hxy | hyx⟩
    · refine ⟨hne, ⟨s(x, x * g), ⟨x, g, hg, rfl⟩⟩, Set.mem_univ _, ?_⟩
      change s(x, x * g) = s(x, y)
      rw [hxy]
    · refine ⟨hne, ⟨s(y, y * g), ⟨y, g, hg, rfl⟩⟩, Set.mem_univ _, ?_⟩
      change s(y, y * g) = s(x, y)
      rw [← hyx]
      exact Sym2.eq_swap

/-- The right Følner condition: for every finite `K` and `ε > 0` there is a finite nonempty
`A` such that `|(Ak) \ A| < ε |A|` for every `k ∈ K`. -/
def RightFolner (Γ : Type*) [Group Γ] : Prop := by
  classical
  exact ∀ (K : Finset Γ) (ε : ℝ), 0 < ε → ∃ A : Finset Γ, A.Nonempty ∧
    ∀ k ∈ K, (((A.image fun a ↦ a * k) \ A).card : ℝ) < ε * (A.card : ℝ)

/-- The right Følner criterion written with the caller's equality decision procedure. -/
lemma rightFolner_iff {Γ : Type*} [Group Γ] [d : DecidableEq Γ] :
    RightFolner Γ ↔ ∀ (K : Finset Γ) (ε : ℝ), 0 < ε → ∃ A : Finset Γ, A.Nonempty ∧
      ∀ k ∈ K, (((A.image fun a ↦ a * k) \ A).card : ℝ) < ε * (A.card : ℝ) := by
  have hd : (fun a b : Γ ↦ Classical.propDecidable (a = b)) = d := Subsingleton.elim _ _
  unfold RightFolner
  rw [hd]

open scoped Pointwise symmDiff

-- Inversion exchanges right multiplication by `k` with left multiplication by `k⁻¹`.
private lemma card_right_sdiff_inv {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (F : Finset Γ) (k : Γ) :
    ((F⁻¹.image (fun a ↦ a * k)) \ F⁻¹).card = ((k⁻¹ • F) \ F).card := by
  have htranslate : F⁻¹.image (fun a ↦ a * k) = (k⁻¹ • F)⁻¹ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_inv', Finset.mem_inv_smul_finset_iff, smul_eq_mul]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa [mul_assoc] using ha
    · intro hz
      refine ⟨z * k⁻¹, ?_, by simp [mul_assoc]⟩
      simpa only [mul_inv_rev, inv_inv] using hz
  have hinv (A B : Finset Γ) : (A \ B)⁻¹ = A⁻¹ \ B⁻¹ := by
    ext z
    simp only [Finset.mem_inv', Finset.mem_sdiff]
  rw [htranslate, ← hinv, Finset.card_inv]

private lemma card_left_symmDiff {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (F : Finset Γ) (s : Γ) : ((s • F) ∆ F).card = 2 * ((s • F) \ F).card := by
  have hcard : ((s • F) \ F).card = (F \ (s • F)).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (Finset.card_smul_finset s F)
  have hd : Disjoint ((s • F) \ F) (F \ (s • F)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [symmDiff_def]
  change (((s • F) \ F) ∪ (F \ (s • F))).card = _
  rw [Finset.card_union_of_disjoint hd, ← hcard, two_mul]

/-- The right Følner condition is equivalent to Atlas's left-translate criterion for amenability.
Inversion exchanges the translating sides, and symmetric difference counts the two disjoint
one-sided differences, which have equal size for a translate. -/
theorem rightFolner_iff_isAmenable (Γ : Type*) [Group Γ] : RightFolner Γ ↔ IsAmenable Γ := by
  classical
  constructor
  · intro h K ε hε
    obtain ⟨A, hA, hh⟩ := rightFolner_iff.mp h K⁻¹ (ε / 2) (by positivity)
    refine ⟨A⁻¹, ?_, fun s hs ↦ ?_⟩
    · exact Finset.card_pos.mp (by rwa [Finset.card_inv, Finset.card_pos])
    · have hr := hh s⁻¹ (Finset.mem_inv'.mpr (by simpa only [inv_inv] using hs))
      have he : ((s • A⁻¹) \ A⁻¹).card = ((A.image fun a ↦ a * s⁻¹) \ A).card := by
        simpa only [inv_inv] using (card_right_sdiff_inv A⁻¹ s⁻¹).symm
      rw [card_left_symmDiff, he, Finset.card_inv]
      apply (div_lt_iff₀ (by exact_mod_cast Finset.card_pos.mpr hA)).mpr
      push_cast
      linarith
  · intro h
    apply rightFolner_iff.mpr
    intro K ε hε
    obtain ⟨F, hF, hh⟩ := h K⁻¹ ε hε
    refine ⟨F⁻¹, ?_, fun k hk ↦ ?_⟩
    · exact Finset.card_pos.mp (by rwa [Finset.card_inv, Finset.card_pos])
    · have hc : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
      have hb := (div_lt_iff₀ hc).mp
        (hh k⁻¹ (Finset.mem_inv'.mpr (by simpa only [inv_inv] using hk)))
      have hle : ((k⁻¹ • F) \ F).card ≤ ((k⁻¹ • F) ∆ F).card := by
        apply Finset.card_le_card
        rw [symmDiff_def]
        exact le_sup_left
      rw [card_right_sdiff_inv, Finset.card_inv]
      exact (show (((k⁻¹ • F) \ F).card : ℝ) ≤ (((k⁻¹ • F) ∆ F).card : ℝ) by
        exact_mod_cast hle).trans_lt hb

end MathlibExt.Probability.LabelledBondPercolation
