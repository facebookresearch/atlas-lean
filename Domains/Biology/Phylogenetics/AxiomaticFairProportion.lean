/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.FairProportionShapley
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Diversity indices under contraction

A rooted phylogenetic tree is represented by its hierarchy of leaf clusters. Its edges are the
clusters other than the whole leaf set. Contracting an interior edge deletes its nonsingleton
cluster and leaves the lengths of all surviving edges unchanged. This representation includes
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
is edgewise efficiency. On the one-leaf tree the empty sum gives score zero rather than a
strictly positive score; on a nontrivial tree every leaf receives its positive pendant length.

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

/-- For a finite leaf set, a fixed cluster hierarchy, and any length-independent family of
real coefficients, the sum of the leaves' scores equals the sum of edge lengths for every
positive edge-length assignment if and only if the coefficients sum to one on each non-root
cluster. This equivalence does not require descent, neutrality, or nonnegative coefficients.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Lemma 2, doi:10.1007/s11538-023-01183-y; the signed version for
an arbitrary cluster family is derived here. -/
theorem allocationScore_efficient_iff (γ : Finset (Finset X) → Finset X → X → ℝ)
    (H : Finset (Finset X)) :
    (∀ ℓ : Finset X → ℝ, (∀ C ∈ H.erase univ, 0 < ℓ C) →
      ∑ x, allocationScore γ H ℓ x = ∑ C ∈ H.erase univ, ℓ C) ↔
      ∀ C ∈ H.erase univ, ∑ x, γ H C x = 1 := by
  have eval (ℓ : Finset X → ℝ) : ∑ x, allocationScore γ H ℓ x =
      ∑ C ∈ H.erase univ, (∑ x, γ H C x) * ℓ C := by
    simp only [allocationScore, sum_mul]
    exact sum_comm
  constructor
  · intro h C hC
    apply coeff_identifiable (a := fun C => ∑ x, γ H C x) (b := fun _ => 1) _ hC
    intro ℓ hℓ
    simpa only [one_mul, ← eval] using h ℓ hℓ
  · intro h ℓ _
    rw [eval]
    exact sum_congr rfl fun C hC => by rw [h C hC, one_mul]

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
This agreement is for trees with at least two leaves; the one-leaf space is `{0}` by extension.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Definitions 3–4, doi:10.1007/s11538-023-01183-y. -/
def scoreSpace (H : Finset (Finset X)) (ℓ : Finset X → ℝ) : Set (X → ℝ) :=
  {v | ∃ γ, IsDiversityIndex γ ∧ v = allocationScore γ H ℓ}

/-- For a finite leaf set, every fixed rooted hierarchy and every fixed assignment of real
edge lengths have a convex and compact space of diversity-index score vectors. The source
assumes positive lengths; the continuous linear image argument also covers zero and negative
lengths.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Definitions 3–4, Proposition 7 and the preceding compactness
observation, doi:10.1007/s11538-023-01183-y. -/
theorem convex_isCompact_scoreSpace {H : Finset (Finset X)} (hH : IsHierarchy univ H)
    (ℓ : Finset X → ℝ) : Convex ℝ (scoreSpace H ℓ) ∧ IsCompact (scoreSpace H ℓ) := by
  constructor
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨δ, hδ, rfl⟩ a b ha hb hab
    let η K C x := a * γ K C x + b * δ K C x
    refine ⟨η, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro K C hK hC x
      exact add_nonneg (mul_nonneg ha (hγ.nonneg hK hC x)) (mul_nonneg hb (hδ.nonneg hK hC x))
    · intro K C hK hC
      simp only [η, sum_add_distrib, ← mul_sum, hγ.sum_eq_one hK hC, hδ.sum_eq_one hK hC,
        mul_one, hab]
    · intro K C hK hC x hx
      simp [η, hγ.descent hK hC x hx, hδ.descent hK hC x hx]
    · intro K J C D hK hJ hC hD σ he hf hr x hx
      dsimp only [η]
      rw [hγ.neutral hK hJ hC hD σ he hf hr x hx, hδ.neutral hK hJ hC hD σ he hf hr x hx]
    · funext x
      simp [η, allocationScore, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  · let B := Finset (Finset X) → Finset X → X → Set.Icc (0 : ℝ) 1
    let coeff (z : B) K C x : ℝ := z K C x
    let A : Set B := {z | IsDiversityIndex (coeff z)}
    have ev (K : Finset (Finset X)) (C : Finset X) (x : X) :
        Continuous (fun z : B => coeff z K C x) := by dsimp [coeff]; fun_prop
    have hclosed : IsClosed A := by
      apply isClosed_of_closure_subset
      intro z hz
      have pass {P : B → Prop} (hp : IsClosed {w | P w}) (h : ∀ w ∈ A, P w) : P z :=
        (closure_minimal h hp) hz
      refine ⟨fun _ _ x => (z _ _ x).2.1, ?_, ?_, ?_⟩
      · intro K C hK hC
        exact pass (isClosed_eq (by fun_prop) continuous_const)
          (fun w hw => hw.sum_eq_one hK hC)
      · intro K C hK hC x hx
        exact pass (isClosed_eq (ev K C x) continuous_const) (fun w hw => hw.descent hK hC x hx)
      · intro K J C D hK hJ hC hD σ he hf hr x hx
        exact pass (isClosed_eq (ev K C x) (ev J D (σ x)))
          (fun w hw => hw.neutral hK hJ hC hD σ he hf hr x hx)
    let F (z : B) := allocationScore (coeff z) H ℓ
    have hcF : Continuous F := by
      apply continuous_pi
      intro x
      change Continuous (fun z : B => ∑ C ∈ H.erase univ, coeff z H C x * ℓ C)
      fun_prop
    have hspace : scoreSpace H ℓ = F '' A := by
      ext v
      constructor
      · rintro ⟨γ, hg, rfl⟩
        let z : B := fun K C x => if h : γ K C x ∈ Set.Icc (0 : ℝ) 1 then ⟨γ K C x, h⟩
          else ⟨0, by simp⟩
        have same {K C} (hK : IsHierarchy univ K) (hC : C ∈ K.erase univ) (x : X) :
            coeff z K C x = γ K C x := by
          have h : γ K C x ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hg.nonneg hK hC x, (coefficient_bounds hg hK hC).1 x⟩
          simp only [coeff, z, h, ↓reduceDIte]
        refine ⟨z, ⟨fun _ _ x => (z _ _ x).2.1, ?_, ?_, ?_⟩, ?_⟩
        · intro K C hK hC
          simpa only [same hK hC] using hg.sum_eq_one hK hC
        · intro K C hK hC x hx
          rw [same hK hC, hg.descent hK hC x hx]
        · intro K J C D hK hJ hC hD σ he hf hr x hx
          rw [same hK hC, same hJ hD, hg.neutral hK hJ hC hD σ he hf hr x hx]
        · funext x
          exact sum_congr rfl fun C hC => congrArg (· * ℓ C) (same hH hC x)
      · rintro ⟨z, hz, rfl⟩
        exact ⟨coeff z, hz, rfl⟩
    rw [hspace]
    exact hclosed.isCompact.image hcF

/-! ### Indices that distinguish leaves not belonging to cherries

At clusters of a specified size, share the length among the leaves outside all two-leaf
subclusters, unless there are none. At all other clusters use the uniform distribution. These
rules apply to every tree, not just to the tree used in the example.
-/

private def outsideCherries (H : Finset (Finset X)) (C : Finset X) : Finset X :=
  C.filter fun x => ∀ B ∈ H, B ⊆ C → B.card = 2 → x ∉ B

private def recipients (k : ℕ) (H : Finset (Finset X)) (C : Finset X) : Finset X :=
  if C.card = k ∧ (outsideCherries H C).Nonempty then outsideCherries H C else C

private noncomputable def preferred (k : ℕ) (H : Finset (Finset X)) (C : Finset X) (x : X) : ℝ :=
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
      have invMap : (C.map σ.toEmbedding).map σ.symm.toEmbedding = C := by
        ext z
        simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
      have rev : ∀ B ∈ H, B ⊆ (C.map σ.toEmbedding).map σ.symm.toEmbedding →
          B.map σ.symm.symm.toEmbedding ∈ K := by simpa [invMap] using fwd
      simpa [invMap] using aux σ.symm rev hy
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
    exact ite_eq_right (fun hh => hx (hs hh))
  neutral := by
    intro H K C D _ _ _ _ σ he fwd bwd x _
    have hm := recipients_map σ he fwd bwd k
    rw [preferred, preferred, ← hm]
    simp

/-- The Fair Proportion coefficient rule on any finite leaf set is a diversity index and is
continuous under contraction of interior edges. On every non-root cluster `C`, it gives each
leaf of `C` the reciprocal of its cardinality and every other leaf zero. Continuity takes the
right limit at zero with every other edge length fixed and positive.

Sources: K. Manson and M. Steel, *Spaces of Phylogenetic Diversity Indices: Combinatorial and
Geometric Properties* (2023), Section 2 and Theorem 6, doi:10.1007/s11538-023-01183-y. -/
theorem fairProportion_coefficients_spec :
    let γ := fun (_ : Finset (Finset X)) (C : Finset X) (x : X) =>
      if x ∈ C then 1 / (C.card : ℝ) else 0
    IsDiversityIndex γ ∧ ContractionContinuous γ := by
  dsimp only
  have hrec (H : Finset (Finset X)) (C : Finset X) : recipients 0 H C = C := by
    by_cases hc : C = ∅
    · simp [recipients, outsideCherries, hc]
    · simp [recipients, hc]
  have h := preferred_isIndex (X := X) 0
  have hp : preferred (X := X) 0 = fun _ (C : Finset X) x =>
      if x ∈ C then 1 / (C.card : ℝ) else 0 := by
    funext H C x
    rw [preferred, hrec]
  rw [hp] at h
  refine ⟨h, (contractionContinuous_iff_fairProportion h).2 fun H _ ℓ _ x => ?_⟩
  rw [allocationScore, fairProportion_apply, sum_filter]
  refine sum_congr rfl fun C _ => ?_
  split_ifs <;> simp [div_eq_inv_mul]

/-! ### A seven-leaf hierarchy with two copies of an asymmetric three-leaf subtree -/

-- Exhaustive incidence and isomorphism checks for this fixed finite hierarchy.
section SevenLeaves

set_option maxRecDepth 8192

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
  {univ, {0, 1, 2, 3, 4, 5}, {0, 1, 2}, {3, 4, 5}, {1, 2}, {4, 5},
    {0}, {1}, {2}, {3}, {4}, {5}, {6}}

/-- On the hierarchy `(6,((0,(1,2)),(3,(4,5))))`, assign length two to the six-leaf clade,
length `L` to the clade `{3,4,5}`, and length one to all remaining edges. The leaf and cluster
coordinates are fixed for every real `L`; the edge lengths are positive when `0 < L`.

Sources: constructed here for the score space of Manson and Steel (2023), Definitions 2–4,
doi:10.1007/s11538-023-01183-y. -/
noncomputable def twinLengths (L : ℝ) (C : Finset (Fin 7)) : ℝ :=
  if C = {0, 1, 2, 3, 4, 5} then 2 else if C = {3, 4, 5} then L else 1

private theorem twin_hierarchy : IsHierarchy univ twinTriplets := by
  unfold IsHierarchy
  decide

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
set_option maxHeartbeats 2500000 in
-- Each of the seven score coordinates checks concrete cluster incidences and symmetries.
private theorem score_form {γ : Finset (Finset Taxon) → Finset Taxon → Taxon → ℝ}
    (h : IsDiversityIndex γ) (L : ℝ) :
    allocationScore γ twinTriplets (twinLengths L) = offset L +
      (2 * γ twinTriplets six 0) • direction 1 + γ twinTriplets leftThree 0 • direction L := by
  let g := γ twinTriplets
  have eqs {C D : Finset Taxon} {x y : Taxon} (s : Fin 3)
      (hc : C ∈ twinTriplets.erase univ := by decide)
      (hd : D ∈ twinTriplets.erase univ := by decide)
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
  have len6 : twinLengths L six = 2 := ite_eq_left rfl
  have lenR : twinLengths L rightThree = L := by
    change (if rightThree = six then 2 else if rightThree = rightThree then L else 1) = L
    rw [ite_eq_right (by decide), ite_eq_left rfl]
  have len (C : Finset Taxon) (hc : C ≠ six) (hr : C ≠ rightThree) : twinLengths L C = 1 := by
    change (if C = six then 2 else if C = rightThree then L else 1) = 1
    rw [ite_eq_right hc, ite_eq_right hr]
  rw [sum_twin_edges]
  fin_cases x <;> simp (disch := decide) [*, offset, direction] <;> ring

private theorem twin_vectorSpan (L : ℝ) : vectorSpan ℝ (scoreSpace twinTriplets (twinLengths L)) =
    Submodule.span ℝ {direction 1, direction L} := by
  let S := scoreSpace twinTriplets (twinLengths L)
  let M := Submodule.span ℝ ({direction 1, direction L} : Set (Taxon → ℝ))
  have d₁ : direction 1 ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have d₂ : direction L ∈ M := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hm {v : Taxon → ℝ} (hv : v ∈ S) : v - offset L ∈ M := by
    obtain ⟨γ, hg, rfl⟩ := hv
    rw [score_form hg]
    convert M.add_mem (M.smul_mem (2 * γ twinTriplets six 0) d₁)
      (M.smul_mem (γ twinTriplets leftThree 0) d₂) using 1
    abel
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨v, hv, w, hw, rfl⟩
    change v - w ∈ M
    convert M.sub_mem (hm hv) (hm hw) using 1
    abel
  · have witness (k : ℕ) : allocationScore (preferred k) twinTriplets (twinLengths L) ∈ S :=
      ⟨_, preferred_isIndex k, rfl⟩
    have val (k : ℕ) (C : Finset Taxon) (n : ℕ)
        (hx : 0 ∈ recipients k twinTriplets C := by decide)
        (hc : (recipients k twinTriplets C).card = n := by decide) :
        preferred k twinTriplets C 0 = 1 / (n : ℝ) := by simp [preferred, hx, hc]
    have lift (k : ℕ) (v : Taxon → ℝ)
        (hk : (3 / 2 : ℝ) • (allocationScore (preferred k) twinTriplets (twinLengths L) -
          allocationScore (preferred 0) twinTriplets (twinLengths L)) = v) :
        v ∈ vectorSpan ℝ S := hk ▸ (vectorSpan ℝ S).smul_mem (3 / 2 : ℝ)
          (vsub_mem_vectorSpan ℝ (witness k) (witness 0))
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · apply lift 6
      rw [score_form (preferred_isIndex 6), score_form (preferred_isIndex 0), val 6 six 2,
        val 6 leftThree 3, val 0 six 6, val 0 leftThree 3]
      module
    · apply lift 3
      rw [score_form (preferred_isIndex 3), score_form (preferred_isIndex 0), val 3 six 6,
        val 3 leftThree 1, val 0 six 6, val 0 leftThree 3]
      module

/-- The affine dimension of the diversity-index score space changes on the same seven-leaf
rooted hierarchy `(6,((0,(1,2)),(3,(4,5))))`. Give the edge above the six leaves length two
and all other edges length one. The score space then has affine dimension one; changing just
the edge above `{3,4,5}` from length one to length two gives affine dimension two. The affine
dimension is the real dimension of the span of all differences of score vectors.

Sources: derived here from Manson and Steel (2023), Definitions 1–4,
doi:10.1007/s11538-023-01183-y. -/
theorem twinTriplets_scoreSpace_dimensions :
    Module.finrank ℝ (vectorSpan ℝ (scoreSpace twinTriplets (twinLengths 1))) = 1 ∧
    Module.finrank ℝ (vectorSpan ℝ (scoreSpace twinTriplets (twinLengths 2))) = 2 := by
  rw [twin_vectorSpan, twin_vectorSpan]
  have nz (t : ℝ) : direction t ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [direction] at this
  constructor
  · have hi : LinearIndependent ℝ (fun _ : Unit => direction 1) :=
      linearIndependent_unique_iff.mpr (nz _)
    have hr : Set.range (fun _ : Unit => direction 1) = {direction 1} := Set.range_const
    rw [Set.pair_eq_singleton, ← hr]
    exact finrank_span_eq_card hi
  · have hi : LinearIndependent ℝ (![direction 1, direction 2] : Fin 2 → Taxon → ℝ) := by
      apply linearIndependent_fin2.mpr
      refine ⟨nz _, fun a ha => ?_⟩
      have h0 := congrFun ha 0
      have h3 := congrFun ha 3
      norm_num [direction] at h0 h3
      linarith
    have hr : Set.range (![direction 1, direction 2] : Fin 2 → Taxon → ℝ) =
        {direction 1, direction 2} := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | h)
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Set.mem_singleton_iff.mp h).symm⟩
    rw [← hr]
    exact finrank_span_eq_card hi

end SevenLeaves

end Domains.Biology.Phylogenetics.AxiomaticFairProportion
