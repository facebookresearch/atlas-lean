/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Overlap

/-!
# Clusters, realized splits and overlap

The cluster roots and leaf sets of the colouring of `T⁰`, the vertices of a cluster realized by an
edge of `T#`, and the overlap set `O`: pairs of a cluster and a vertex of it whose split is
realized by an edge of `T#` that also separates two leaves of another cluster.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

section defs

variable (T₀ T₁ : UTree X)

/- The cluster roots. -/
noncomputable def CR : Finset (List Bool) := T₀.labels.toFinset.image (croot ℓ M T₀)

/- The leaves of the cluster rooted at `c`. -/
noncomputable def Scl (c : List Bool) : Finset X :=
  T₀.labels.toFinset.filter fun x => croot ℓ M T₀ x = c

/- The edge `f` of `T#` separates two leaves of `S`. -/
def Sep₁ (f : List Bool) (S : Finset X) : Prop :=
  ∃ a ∈ S, ∃ a' ∈ S, f ∈ ancE (uaddr T₁ a) ∧ f ∉ ancE (uaddr T₁ a')

/- The edge `f` of `T#` realizes on `S` the split of the vertex `v` of `T⁰`. -/
def Realizes (S : Finset X) (v f : List Bool) : Prop :=
  ∀ a ∈ S, ∀ a' ∈ S, ((v <+: uaddr T₀ a ↔ v <+: uaddr T₀ a') ↔
    (f ∈ ancE (uaddr T₁ a) ↔ f ∈ ancE (uaddr T₁ a')))

/- The leaves of `S` below `v` in `T⁰`. -/
def cladeOf (S : Finset X) (v : List Bool) : Finset X := S.filter fun x => v <+: uaddr T₀ x

/- A canonical vertex for a split of `S`: the longest common prefix of its proper nonempty
clade. -/
def Canon (S : Finset X) (v : List Bool) : Prop :=
  (cladeOf T₀ S v).Nonempty ∧ cladeOf T₀ S v ≠ S ∧
    v = lcpL ((cladeOf T₀ S v).toList.map (uaddr T₀))

/- The vertices of `T⁰`: the prefixes of the leaf addresses. -/
noncomputable def Vset : Finset (List Bool) :=
  T₀.labels.toFinset.biUnion fun x => (uaddr T₀ x).inits.toFinset

/- **The overlap set**: a cluster and a canonical vertex of it whose split is realized by an
edge of `T#` that also separates two leaves of another cluster. -/
noncomputable def Opairs : Finset (List Bool × List Bool) := by
  classical
  exact (CR ℓ M T₀ ×ˢ Vset T₀).filter fun cv => Canon T₀ (Scl ℓ M T₀ cv.1) cv.2 ∧
    ∃ f, Realizes T₀ T₁ (Scl ℓ M T₀ cv.1) cv.2 f ∧
      ∃ c' ∈ CR ℓ M T₀, c' ≠ cv.1 ∧ Sep₁ T₁ f (Scl ℓ M T₀ c')

/- A clean cluster: no edge of `T#` separates two of its leaves and two leaves of another
cluster. -/
def Clean (c : List Bool) : Prop :=
  ∀ f, Sep₁ T₁ f (Scl ℓ M T₀ c) → ∀ c' ∈ CR ℓ M T₀, c' ≠ c → ¬Sep₁ T₁ f (Scl ℓ M T₀ c')

end defs

variable {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

include hL₀ hnd₀ in
theorem scl_croot (hℓ : 1 ≤ ℓ) (a : X) : Scl ℓ M T₀ (croot ℓ M T₀ a) = clLeaves ℓ M T₀ a := by
  obtain ⟨P, hP, hPa, haP⟩ := clLeaves_spec ℓ M hL₀ a
  ext x
  simp only [Scl, Finset.mem_filter, List.mem_toFinset, hPa]
  constructor
  · rintro ⟨-, hx⟩
    obtain ⟨Q, hQ, hQx, hxQ⟩ := clLeaves_spec ℓ M hL₀ x
    rw [hx, hP] at hQ; cases hQ; exact hxQ
  · intro hx
    exact ⟨hL₀ x, croot_of_mem ℓ M hL₀ hnd₀ hℓ hP hx⟩

theorem mem_vset {v : List Bool} {x : X} (hx : x ∈ T₀.labels) (h : v <+: uaddr T₀ x) :
    v ∈ Vset T₀ :=
  Finset.mem_biUnion.mpr
      ⟨x, List.mem_toFinset.mpr hx, List.mem_toFinset.mpr (List.mem_inits _ _ |>.mpr h)⟩

/- **Canonical representatives**: a realized nontrivial split has a canonical vertex with the
same clade. -/
theorem exists_canon {S : Finset X} {v f : List Bool} (hR : Realizes T₀ T₁ S v f)
    (hne : (cladeOf T₀ S v).Nonempty) (hns : cladeOf T₀ S v ≠ S) :
    ∃ v', Canon T₀ S v' ∧ Realizes T₀ T₁ S v' f ∧ cladeOf T₀ S v' = cladeOf T₀ S v := by
  set L := (cladeOf T₀ S v).toList.map (uaddr T₀)
  have hL : L ≠ [] := by
    obtain ⟨x, hx⟩ := hne
    intro h
    have : uaddr T₀ x ∈ L := List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩
    rw [h] at this; simp at this
  have hmem : ∀ x ∈ cladeOf T₀ S v, lcpL L <+: uaddr T₀ x := fun x hx =>
    (prefix_lcpL hL).mp (List.prefix_refl _) _ (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
  have hvL : v <+: lcpL L := (prefix_lcpL hL).mpr fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hcl : cladeOf T₀ S (lcpL L) = cladeOf T₀ S v := by
    ext x
    simp only [cladeOf, Finset.mem_filter]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, hvL.trans h⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, hmem x (Finset.mem_filter.mpr ⟨hx, h⟩)⟩
  have hiff : ∀ x ∈ S, (lcpL L <+: uaddr T₀ x ↔ v <+: uaddr T₀ x) := fun x hx => by
    have := congrArg (x ∈ ·) hcl
    simp only [cladeOf, Finset.mem_filter, eq_iff_iff] at this
    simpa [hx] using this
  refine ⟨lcpL L, ⟨hcl ▸ hne, hcl ▸ hns, by rw [hcl]⟩, fun a ha a' ha' => ?_, hcl⟩
  rw [hiff a ha, hiff a' ha']
  exact hR a ha a' ha'

include hL₀ hnd₀ in
/- **Clusters match** when the colouring's predicate implies matching. -/
theorem scl_match (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (a : X) : ∀ y ∈ Scl ℓ M T₀ (croot ℓ M T₀ a), ∀ z ∈ Scl ℓ M T₀ (croot ℓ M T₀ a),
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z) := by
  rw [scl_croot ℓ M hL₀ hnd₀ (by omega)]
  obtain ⟨P, hP, hPa, -⟩ := clLeaves_spec ℓ M hL₀ a
  obtain ⟨C, hC, -, hsh⟩ := croot_shape ℓ M hL₀ hnd₀ hℓ a
  rw [hP] at hC; cases hC
  rw [hPa]
  rcases hsh with ⟨z', rfl, -⟩ | ⟨-, -, hm, -⟩
  · intro y hy z hz
    simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hy hz; rw [hy, hz,
        edist_self, edist_self]
  · exact hMM _ hm

variable (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w) (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ hnd₀ in
/- **An unclean cluster has an overlap pair.** -/
theorem opair_of_unclean (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {a : X} (h : ¬Clean ℓ M T₀ T₁ (croot ℓ M T₀ a)) :
    ∃ v, (croot ℓ M T₀ a, v) ∈ Opairs ℓ M T₀ T₁ := by
  classical
  simp only [Clean, not_forall, not_not] at h
  obtain ⟨f, ⟨x, hx, x', hx', hfx, hfx'⟩, c', hc', hne, hsep⟩ := h
  obtain ⟨v, ⟨y, hy, hyv⟩, ⟨y', hy', hy'v⟩, hR⟩ := realize hpos₀ hpos₁ hL₀ hL₁
    (scl_match ℓ M hL₀ hnd₀ hℓ hMM a) hx hx' hfx hfx'
  have hne1 : (cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v).Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨hy, hyv⟩⟩
  have hne2 : cladeOf T₀ (Scl ℓ M T₀ (croot ℓ M T₀ a)) v ≠ Scl ℓ M T₀ (croot ℓ M T₀ a) := by
    intro h; rw [← h] at hy'; exact hy'v (Finset.mem_filter.mp hy').2
  obtain ⟨v', hC, hR', hcl⟩ := exists_canon hR hne1 hne2
  refine ⟨v', ?_⟩
  simp only [Opairs, Finset.mem_filter, Finset.mem_product]
  obtain ⟨z, hz⟩ := hC.1
  have hz' := Finset.mem_filter.mp hz
  refine ⟨⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hL₀ a)),
    mem_vset (hL₀ z) hz'.2⟩, hC, f, hR', c', hc', hne, hsep⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
