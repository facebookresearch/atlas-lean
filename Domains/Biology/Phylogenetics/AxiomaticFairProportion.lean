/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.FairProportionShapley
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Diversity indices under contraction

A rooted phylogenetic tree is represented by its hierarchy of leaf clusters. Its edges are the
clusters other than the whole leaf set. Contracting an interior edge deletes its nonsingleton
cluster and leaves the lengths of all surviving edges unchanged. This representation admits
multifurcations, including the stars obtained by repeatedly contracting interior edges.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.AxiomaticFairProportion

open Finset Filter Topology Cslib.Bioinformatics.Phylogenetics.Splits FairProportionShapley

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For a finite leaf set `X`, a hierarchy `H` represented by a family of clusters, real
length-independent coefficients `γ H C x` and real lengths `ℓ C`, the score of `x` is the sum
of `γ H C x * ℓ C` over all non-root clusters `C` of `H`. The formula extends from positive
lengths to arbitrary real lengths.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Definition 1, doi:10.1007/s11538-023-01183-y. -/
noncomputable def allocationScore (γ : Finset (Finset X) → Finset X → X → ℝ)
    (H : Finset (Finset X)) (ℓ : Finset X → ℝ) (x : X) : ℝ :=
  ∑ C ∈ H.erase univ, γ H C x * ℓ C

/-- A length-independent real coefficient family on the rooted phylogenetic trees on a finite
leaf set `X` is a diversity index if, on each hierarchy `H`, every non-root cluster `C` has a
nonnegative column summing to one, supported on `C`, and corresponding leaves of isomorphic
pendant subtrees receive equal coefficients. A pendant isomorphism is a permutation of the
leaf set taking one cluster to the other and carrying their subclusters to one another in both
directions. Every bijection between two such clusters extends to a permutation of `X`.
Scores are the coefficient-weighted sums of edge lengths (`allocationScore`); normalization
is edgewise efficiency. For a tree with no edges the sum is empty.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Definitions 1–2 and Lemma 2, doi:10.1007/s11538-023-01183-y. -/
structure IsDiversityIndex (γ : Finset (Finset X) → Finset X → X → ℝ) : Prop where
  nonneg : ∀ {H C}, IsHierarchy univ H → C ∈ H.erase univ → ∀ x, 0 ≤ γ H C x
  sum_eq_one : ∀ {H C}, IsHierarchy univ H → C ∈ H.erase univ → ∑ x, γ H C x = 1
  descent : ∀ {H C}, IsHierarchy univ H → C ∈ H.erase univ → ∀ x ∉ C, γ H C x = 0
  neutral : ∀ {H K C D}, IsHierarchy univ H → IsHierarchy univ K → C ∈ H.erase univ →
    D ∈ K.erase univ → ∀ σ : Equiv.Perm X, C.map σ.toEmbedding = D →
    (∀ B ∈ H, B ⊆ C → B.map σ.toEmbedding ∈ K) →
    (∀ B ∈ K, B ⊆ D → B.map σ.symm.toEmbedding ∈ H) → ∀ x ∈ C, γ H C x = γ K D (σ x)

/-- For a diversity index on a finite leaf set, each coefficient of a non-root cluster in a
rooted phylogenetic hierarchy is at most one, the coefficients on its descendant leaves sum to
one, and for a singleton cluster its unique leaf receives the full unit share.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Proposition 3, doi:10.1007/s11538-023-01183-y. -/
theorem coefficient_bounds {γ : Finset (Finset X) → Finset X → X → ℝ} (h : IsDiversityIndex γ)
    {H C} (hH : IsHierarchy univ H) (hC : C ∈ H.erase univ) :
    (∀ x, γ H C x ≤ 1) ∧ (∑ x ∈ C, γ H C x = 1) ∧ (∀ x, C = {x} → γ H C x = 1) := by
  have hs : ∑ x ∈ C, γ H C x = 1 := (sum_subset (subset_univ C)
    (fun x _ hx => h.descent hH hC x hx)).trans (h.sum_eq_one hH hC)
  refine ⟨fun x => (single_le_sum (f := γ H C) (fun y _ => h.nonneg hH hC y)
    (mem_univ x)).trans_eq (h.sum_eq_one hH hC), hs, ?_⟩
  rintro x rfl
  simpa using hs

/-- For real coefficient scores on hierarchies on a finite leaf set, contraction continuity
requires that for every interior edge `C` (non-root and of cardinality greater than one),
every leaf, and every choice of positive surviving lengths, the right limit of its score as
the length of `C` tends to zero equals its score on the hierarchy with `C` erased.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Section 4, Theorem 6, doi:10.1007/s11538-023-01183-y. -/
def ContractionContinuous (γ : Finset (Finset X) → Finset X → X → ℝ) : Prop :=
  ∀ {H C}, IsHierarchy univ H → C ∈ H.erase univ → 1 < C.card → ∀ ℓ : Finset X → ℝ,
    (∀ D ∈ (H.erase C).erase univ, 0 < ℓ D) → ∀ x,
    Tendsto (fun t => allocationScore γ H (Function.update ℓ C t) x) (𝓝[>] 0)
      (𝓝 (allocationScore γ (H.erase C) ℓ x))

private theorem hierarchy_erase {H : Finset (Finset X)} {C} (hH : IsHierarchy univ H)
    (hC : C ∈ H.erase univ) (hi : 1 < C.card) : IsHierarchy univ (H.erase C) := by
  refine ⟨mem_erase.mpr ⟨(mem_erase.mp hC).1.symm, hH.1⟩, fun D hD =>
    hH.2.1 D (mem_of_mem_erase hD), fun x hx => mem_erase.mpr ⟨?_, hH.2.2.1 x hx⟩,
    fun A hA B hB => hH.2.2.2 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)⟩
  rintro rfl
  simp at hi

private theorem score_tendsto (γ : Finset (Finset X) → Finset X → X → ℝ)
    {H C} (hC : C ∈ H.erase univ) (ℓ : Finset X → ℝ) (x : X) :
    Tendsto (fun t => allocationScore γ H (Function.update ℓ C t) x) (𝓝[>] 0)
      (𝓝 (∑ D ∈ (H.erase C).erase univ, γ H D x * ℓ D)) := by
  have eqn (t : ℝ) : allocationScore γ H (Function.update ℓ C t) x =
      γ H C x * t + ∑ D ∈ (H.erase C).erase univ, γ H D x * ℓ D := by
    have hE : (H.erase univ).erase C = (H.erase C).erase univ := by
      ext B
      simp only [mem_erase]
      tauto
    rw [allocationScore, ← add_sum_erase _ _ hC, hE, Function.update_self]
    congr 1
    refine sum_congr rfl fun D hD => ?_
    rw [Function.update_of_ne (mem_erase.mp (mem_of_mem_erase hD)).1]
  simp_rw [eqn]
  simpa using ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add
    tendsto_const_nhds : Tendsto (fun t : ℝ => γ H C x * t +
      ∑ D ∈ (H.erase C).erase univ, γ H D x * ℓ D) (𝓝[>] 0) _)

private theorem coeff_identifiable {ι : Type*} {E : Finset ι} {a b : ι → ℝ}
    (h : ∀ ℓ : ι → ℝ, (∀ i ∈ E, 0 < ℓ i) → ∑ i ∈ E, a i * ℓ i = ∑ i ∈ E, b i * ℓ i)
    {j : ι} (hj : j ∈ E) : a j = b j := by
  classical
  have h₁ := h (fun _ => 1) (by simp)
  simp only [mul_one] at h₁
  have h₂ := h (fun i => 1 + if i = j then 1 else 0) (by intro i _; split_ifs <;> norm_num)
  simpa [mul_add, mul_ite, sum_add_distrib, hj, h₁] using h₂

private theorem surviving_coeff {γ : Finset (Finset X) → Finset X → X → ℝ}
    (hc : ContractionContinuous γ) {H C} (hH : IsHierarchy univ H) (hC : C ∈ H.erase univ)
    (hi : 1 < C.card) {D} (hD : D ∈ (H.erase C).erase univ) (x : X) :
    γ H D x = γ (H.erase C) D x := by
  apply coeff_identifiable (E := (H.erase C).erase univ) (a := fun B => γ H B x)
    (b := fun B => γ (H.erase C) B x) _ hD
  intro ℓ hℓ
  exact tendsto_nhds_unique (score_tendsto γ hC ℓ x) (hc hH hC hi ℓ hℓ x)

private theorem equal_on_star {γ : Finset (Finset X) → Finset X → X → ℝ} (h : IsDiversityIndex γ)
    {H C} (hH : IsHierarchy univ H) (hC : C ∈ H.erase univ)
    (flat : ∀ B ∈ H, B ⊆ C → B ≠ C → B.card ≤ 1) {x y} (hx : x ∈ C) (hy : y ∈ C) :
    γ H C x = γ H C y := by
  let σ := Equiv.swap x y
  have hσ : C.map σ.toEmbedding = C := map_perm (σ := σ) fun z hz => by
    by_contra hn
    exact hz (Equiv.swap_apply_of_ne_of_ne (fun he => hn (he ▸ hx)) (fun he => hn (he ▸ hy)))
  have maps : ∀ B ∈ H, B ⊆ C → B.map σ.toEmbedding ∈ H := by
    intro B hB hBC
    by_cases he : B = C
    · simpa [he, hσ] using mem_of_mem_erase hC
    · have hpos := (hH.2.1 B hB).1.card_pos
      obtain ⟨z, rfl⟩ := card_eq_one.mp (le_antisymm (flat B hB hBC he) hpos)
      simpa using hH.2.2.1 (σ z) (mem_univ _)
  simpa [σ] using h.neutral hH hH hC hC σ hσ maps (by simpa [σ] using maps) x hx

private theorem uniform_coeff {γ : Finset (Finset X) → Finset X → X → ℝ} (h : IsDiversityIndex γ)
    (hc : ContractionContinuous γ) (H : Finset (Finset X)) (hH : IsHierarchy univ H)
    (C : Finset X) (hC : C ∈ H.erase univ) (x : X) (hx : x ∈ C) :
    γ H C x = 1 / (C.card : ℝ) := by
  by_cases hf : ∀ B ∈ H, B ⊆ C → B ≠ C → B.card ≤ 1
  · have hsum := (coefficient_bounds h hH hC).2.1
    have heq := sum_congr (s₁ := C) rfl (fun y hy => equal_on_star h hH hC hf hy hx)
    rw [heq, sum_const, nsmul_eq_mul] at hsum
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨x, hx⟩).ne')).2
      (by rwa [mul_comm])
  · push Not at hf
    obtain ⟨B, hB, hBC, hne, hi⟩ := hf
    have hbRoot : B ≠ univ := fun he => (mem_erase.mp hC).1
      (Finset.Subset.antisymm (subset_univ _) (he ▸ hBC))
    have hbEdge := mem_erase.mpr ⟨hbRoot, hB⟩
    have hC' : C ∈ (H.erase B).erase univ :=
      mem_erase.mpr ⟨(mem_erase.mp hC).1, mem_erase.mpr ⟨hne.symm, mem_of_mem_erase hC⟩⟩
    exact (surviving_coeff hc hH hbEdge hi hC' x).trans
      (uniform_coeff h hc (H.erase B) (hierarchy_erase hH hbEdge hi) C hC' x hx)
termination_by H.card
decreasing_by exact card_erase_lt_of_mem hB

/-- On the rooted phylogenetic hierarchies on a finite leaf set `X`, suppose `γ` gives
nonnegative, efficient, descendant-supported, shape-neutral coefficients as in `IsDiversityIndex`.
The scores tend to the contracted tree's scores when any interior edge shrinks to zero through
positive lengths, for every leaf and every positive assignment of the other lengths, if and only
if on every hierarchy with positive edge lengths they agree with Fair Proportion (the sum of
each ancestral edge length divided by its descendant leaf count). The root has no incoming edge.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Theorem 6, doi:10.1007/s11538-023-01183-y. -/
theorem contractionContinuous_iff_fairProportion {γ : Finset (Finset X) → Finset X → X → ℝ}
    (h : IsDiversityIndex γ) : ContractionContinuous γ ↔
      ∀ H : Finset (Finset X), IsHierarchy univ H → ∀ ℓ : Finset X → ℝ,
        (∀ C ∈ H.erase univ, 0 < ℓ C) → ∀ x,
        allocationScore γ H ℓ x = fairProportion (H.erase univ) ℓ x := by
  constructor
  · intro hc H hH ℓ _ x
    rw [allocationScore, fairProportion_apply, sum_filter]
    refine sum_congr rfl fun C hC => ?_
    by_cases hx : x ∈ C
    · simp [hx, uniform_coeff h hc H hH C hC x hx, div_eq_inv_mul]
    · simp [hx, h.descent hH hC x hx]
  · intro hFP
    have coeff {H : Finset (Finset X)} (hH : IsHierarchy univ H) {C} (hC : C ∈ H.erase univ)
        (x : X) : γ H C x = if x ∈ C then 1 / (C.card : ℝ) else 0 := by
      apply coeff_identifiable (E := H.erase univ) (a := fun D => γ H D x)
        (b := fun D => if x ∈ D then 1 / (D.card : ℝ) else 0) _ hC
      intro ℓ hℓ
      rw [← allocationScore, hFP H hH ℓ hℓ x, fairProportion_apply, sum_filter]
      refine sum_congr rfl fun D _ => ?_
      split_ifs <;> simp [div_eq_inv_mul]
    intro H C hH hC hi ℓ _ x
    convert score_tendsto γ hC ℓ x using 2
    unfold allocationScore
    refine sum_congr rfl fun D hD => ?_
    have hD' : D ∈ H.erase univ :=
      mem_erase.mpr ⟨(mem_erase.mp hD).1, mem_of_mem_erase (mem_of_mem_erase hD)⟩
    rw [coeff (hierarchy_erase hH hC hi) hD, coeff hH hD']

/-- For a finite leaf set, a hierarchy `H` and real edge lengths `ℓ`, the space of index
score vectors consists of the scores of all diversity indices on those leaves, using the
non-root clusters of `H` as the edges. Positive edge lengths give the source's space.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Definitions 3–4, doi:10.1007/s11538-023-01183-y. -/
def scoreSpace (H : Finset (Finset X)) (ℓ : Finset X → ℝ) : Set (X → ℝ) :=
  {v | ∃ γ, IsDiversityIndex γ ∧ v = allocationScore γ H ℓ}

/-! ### Indices that distinguish leaves not belonging to cherries

At clusters of a specified size, share the length among the leaves outside all two-leaf
subclusters, unless there are none. At all other clusters use the uniform distribution. These
rules apply to every tree, not just to the tree used in the example.
-/

private def outsideCherries (H : Finset (Finset X)) (C : Finset X) : Finset X :=
  C.filter fun x => ∀ B ∈ H, B ⊆ C → B.card = 2 → x ∉ B

private def recipients (k : ℕ) (H : Finset (Finset X)) (C : Finset X) : Finset X :=
  if C.card = k ∧ (outsideCherries H C).Nonempty then outsideCherries H C else C

private def preferred (k : ℕ) (H : Finset (Finset X)) (C : Finset X) (x : X) : ℝ :=
  if x ∈ recipients k H C then 1 / ((recipients k H C).card : ℝ) else 0

private theorem recipients_map {H K : Finset (Finset X)} {C D : Finset X} (σ : Equiv.Perm X)
    (hCD : C.map σ.toEmbedding = D)
    (fwd : ∀ B ∈ H, B ⊆ C → B.map σ.toEmbedding ∈ K)
    (bwd : ∀ B ∈ K, B ⊆ D → B.map σ.symm.toEmbedding ∈ H) (k : ℕ) :
    (recipients k H C).map σ.toEmbedding = recipients k K D := by
  subst D
  have aux {P Q : Finset (Finset X)} {A : Finset X} (π : Equiv.Perm X)
      (back : ∀ B ∈ Q, B ⊆ A.map π.toEmbedding → B.map π.symm.toEmbedding ∈ P)
      {x} (hx : x ∈ outsideCherries P A) : π x ∈ outsideCherries Q (A.map π.toEmbedding) := by
    obtain ⟨ha, hn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_map_of_mem _ ha, fun B hB hBA hc hxB => ?_⟩
    apply hn (B.map π.symm.toEmbedding) (back _ hB hBA) ((map_symm_subset).mpr hBA)
      (by simpa using hc)
    simpa [mem_map_equiv] using hxB
  have he : (outsideCherries H C).map σ.toEmbedding = outsideCherries K (C.map σ.toEmbedding) := by
    ext y
    rw [mem_map_equiv]
    constructor
    · intro hy
      simpa using aux σ bwd hy
    · intro hy
      have rev : ∀ B ∈ H, B ⊆ (C.map σ.toEmbedding).map σ.symm.toEmbedding →
          B.map σ.symm.symm.toEmbedding ∈ K := by simpa using fwd
      simpa using aux σ.symm rev hy
  have hn : (outsideCherries K (C.map σ.toEmbedding)).Nonempty ↔
      (outsideCherries H C).Nonempty := by rw [← he, map_nonempty]
  simp only [recipients, card_map, hn]
  split_ifs <;> first | exact he | rfl

private theorem preferred_isIndex (k : ℕ) : IsDiversityIndex (preferred (X := X) k) where
  nonneg := by intros; unfold preferred; split_ifs <;> positivity
  sum_eq_one := by
    intro H C hH hC
    have hn : (recipients k H C).Nonempty := by
      unfold recipients
      split_ifs with h
      · exact h.2
      · exact (hH.2.1 _ (mem_of_mem_erase hC)).1
    have hc : ((recipients k H C).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_pos.ne'
    simp [preferred, sum_ite_mem, hc]
  descent := by
    intro H C _ _ x hx
    have hs : recipients k H C ⊆ C := by
      unfold recipients
      split_ifs <;> first | exact filter_subset .. | exact Subset.rfl
    simp [preferred, fun hh => hx (hs hh)]
  neutral := by
    intro H K C D _ _ _ _ σ he fwd bwd x _
    have hm := recipients_map σ he fwd bwd k
    rw [preferred, preferred, ← hm]
    simp [mem_map_equiv]

/-! ### A seven-leaf hierarchy with two copies of an asymmetric three-leaf subtree -/

private abbrev Taxon := Fin 7
private abbrev six : Finset Taxon := {0, 1, 2, 3, 4, 5}
private abbrev leftThree : Finset Taxon := {0, 1, 2}
private abbrev rightThree : Finset Taxon := {3, 4, 5}
private abbrev leftTwo : Finset Taxon := {1, 2}
private abbrev rightTwo : Finset Taxon := {4, 5}

/-- The hierarchy on the seven leaves `0,…,6` with topology
`(6,((0,(1,2)),(3,(4,5))))`. Its proper nonsingleton clusters are the six-leaf clade,
its two three-leaf clades and their two cherries.

Sources: constructed here for the score space of Manson and Steel (2023), Definitions 2–4,
doi:10.1007/s11538-023-01183-y. -/
def twinTriplets : Finset (Finset (Fin 7)) :=
  {univ, six, leftThree, rightThree, leftTwo, rightTwo, {0}, {1}, {2}, {3}, {4}, {5}, {6}}

/-- On the hierarchy `(6,((0,(1,2)),(3,(4,5))))`, assign length two to the six-leaf clade,
length `L` to the clade `{3,4,5}`, and length one to all remaining edges. The leaf and cluster
coordinates are fixed for every real `L`; the edge lengths are positive when `0 < L`.

Sources: constructed here for the score space of Manson and Steel (2023), Definitions 2–4,
doi:10.1007/s11538-023-01183-y. -/
def twinLengths (L : ℝ) (C : Finset (Fin 7)) : ℝ :=
  if C = six then 2 else if C = rightThree then L else 1

private theorem twin_hierarchy : IsHierarchy univ twinTriplets := by unfold IsHierarchy; decide

private def symmetries : Fin 3 → Equiv.Perm Taxon :=
  ![Equiv.swap 1 2, Equiv.swap 4 5,
    (Equiv.swap 0 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 5))]

private theorem transport {γ : Finset (Finset Taxon) → Finset Taxon → Taxon → ℝ}
    (h : IsDiversityIndex γ) {C D : Finset Taxon} {x y : Taxon} (s : Fin 3)
    (hC : C ∈ twinTriplets.erase univ) (hD : D ∈ twinTriplets.erase univ)
    (he : C.map (symmetries s).toEmbedding = D) (hx : x ∈ C) (hy : symmetries s x = y) :
    γ twinTriplets C x = γ twinTriplets D y := by
  have fwd : ∀ i B, B ∈ twinTriplets → B.map (symmetries i).toEmbedding ∈ twinTriplets := by decide
  have bwd : ∀ i B, B ∈ twinTriplets → B.map (symmetries i).symm.toEmbedding ∈ twinTriplets := by
    decide
  exact hy ▸ h.neutral twin_hierarchy twin_hierarchy hC hD _ he (fun B hB _ => fwd s B hB)
    (fun B hB _ => bwd s B hB) x hx

private noncomputable def direction (L : ℝ) : Taxon → ℝ := ![1, -1/2, -1/2, L, -L/2, -L/2, 0]

private noncomputable def offset (L : ℝ) : Taxon → ℝ :=
  ![1, 5/2, 5/2, 1, 2+L/2, 2+L/2, 1]

private theorem sum_twin_edges (f : Finset Taxon → ℝ) :
    ∑ C ∈ twinTriplets.erase univ, f C = f six + (f leftThree + (f rightThree +
      (f leftTwo + (f rightTwo + (f {0} + (f {1} + (f {2} + (f {3} + (f {4} +
        (f {5} + f {6})))))))))) := by
  rw [show twinTriplets.erase univ = {six, leftThree, rightThree, leftTwo, rightTwo,
    {0}, {1}, {2}, {3}, {4}, {5}, {6}} by decide]
  simp (disch := decide) only [sum_insert, sum_singleton]

-- Each automorphism here is one of the two cherry flips or the swap of the triplets.
private theorem score_form {γ : Finset (Finset Taxon) → Finset Taxon → Taxon → ℝ}
    (h : IsDiversityIndex γ) (L : ℝ) :
    allocationScore γ twinTriplets (twinLengths L) = offset L +
      (2 * γ twinTriplets six 0) • direction 1 + γ twinTriplets leftThree 0 • direction L := by
  let g := γ twinTriplets
  have eqs {C D : Finset Taxon} {x y : Taxon} (s : Fin 3)
      (hc : C ∈ twinTriplets.erase univ := by decide) (hd : D ∈ twinTriplets.erase univ := by decide)
      (he : C.map (symmetries s).toEmbedding = D := by decide) (hx : x ∈ C := by decide)
      (hy : symmetries s x = y := by decide) : g C x = g D y := transport h s hc hd he hx hy
  have h03 : g six 3 = g six 0 := eqs 2
  have h12 : g six 2 = g six 1 := eqs 0
  have h14 : g six 4 = g six 1 := eqs 2
  have h25 : g six 5 = g six 2 := eqs 2
  have hl : g leftThree 2 = g leftThree 1 := eqs 0
  have hr0 : g rightThree 3 = g leftThree 0 := eqs 2
  have hr1 : g rightThree 4 = g leftThree 1 := eqs 2
  have hr2 : g rightThree 5 = g leftThree 2 := eqs 2
  have ha : g leftTwo 2 = g leftTwo 1 := eqs 0
  have hb : g rightTwo 5 = g rightTwo 4 := eqs 1
  have col (C : Finset Taxon) (hc : C ∈ twinTriplets.erase univ := by decide) :
      ∑ x ∈ C, g C x = 1 := (coefficient_bounds h twin_hierarchy hc).2.1
  have hs := col six
  have ht := col leftThree
  have hA := col leftTwo
  have hB := col rightTwo
  simp (disch := decide) only [six, leftThree, leftTwo, rightTwo, sum_insert, sum_singleton]
    at hs ht hA hB
  have ep (i : Taxon) : ({i} : Finset Taxon) ∈ twinTriplets.erase univ := by fin_cases i <;> decide
  have single (i x : Taxon) : g {i} x = if x = i then 1 else 0 := by
    split_ifs with he
    · exact he ▸ (coefficient_bounds h twin_hierarchy (ep i)).2.2 i rfl
    · exact h.descent twin_hierarchy (ep i) x (by simpa using he)
  have vanish (C : Finset Taxon) (x : Taxon) (hC : C ∈ twinTriplets.erase univ) (hx : x ∉ C) :
      g C x = 0 := h.descent twin_hierarchy hC x hx
  have deepSix : g six 1 = (1 - 2 * g six 0) / 4 := by linarith only [hs, h03, h12, h14, h25]
  have deepThree : g leftThree 1 = (1 - g leftThree 0) / 2 := by linarith only [ht, hl]
  have cA : g leftTwo 1 = 1 / 2 := by linarith only [hA, ha]
  have cB : g rightTwo 4 = 1 / 2 := by linarith only [hB, hb]
  funext x
  change (∑ C ∈ twinTriplets.erase univ, g C x * twinLengths L C) =
    (offset L + (2 * g six 0) • direction 1 + g leftThree 0 • direction L) x
  rw [sum_twin_edges]
  fin_cases x <;>
    simp (disch := decide) only [single, vanish, twinLengths, if_pos, if_neg, hr2, hr1, hr0, h25,
      h14, h12, h03, hl, ha, hb, cA, cB, deepSix, deepThree, offset, direction, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    <;> norm_num <;> ring

end Domains.Biology.Phylogenetics.AxiomaticFairProportion
