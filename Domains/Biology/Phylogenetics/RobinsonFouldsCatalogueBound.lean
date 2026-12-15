/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsCatalogue
public import Domains.Biology.Phylogenetics.RobinsonFouldsOrientedCount
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Sum

/-!
# Lower bound for arbitrary leaf matchings of the split catalogue

A marker identifies its own branch among the nontrivial sides. A preserved
branch fixes all its occurrence leaves. The bound adds the lost branches to the
losses among the cherries; it assumes neither intact matches of gadget copies
nor an optimality condition on the supplied bijection.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open scoped symmDiff

/-- **The broken branches.** These are the triple slots whose entire leaf sets fail to match.

Source: derived here. -/
noncomputable def brokenBranches {n m : ℕ} (e : LeafId n m ≃ LeafId n m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => (branch j).map e.toEmbedding ≠ branch j

private theorem brokenBranches_mem {n m : ℕ} (e : LeafId n m ≃ LeafId n m) (j : Fin m) :
    j ∈ brokenBranches e ↔ (branch j).map e.toEmbedding ≠ branch j := by
  classical
  simp [brokenBranches]

/-- **The elements covered by broken branches.** Take the union of the corresponding triples.

Source: derived here. -/
noncomputable def coveredElements {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (broken : Finset (Fin m)) : Finset (Fin n) := by
  classical
  exact (broken.sigma fun j => Finset.univ.image (triple j)).image Sigma.snd

private theorem triple_mem_covered {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (broken : Finset (Fin m)) {j : Fin m} (hj : j ∈ broken) (i : Fin 3) :
    triple j i ∈ coveredElements triple broken := by
  unfold coveredElements
  apply Finset.mem_image.mpr
  refine ⟨⟨j, triple j i⟩, Finset.mem_sigma.mpr ⟨hj, ?_⟩, rfl⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem marker_fixed {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (j : Fin m) : e (marker j) = marker j := by
  have ht := tags (marker j)
  cases hx : e (marker j) with
  | inl u =>
    rw [hx] at ht
    simp [leafTag, marker] at ht
  | inr r =>
    cases r with
    | inl k =>
      rw [hx] at ht
      have hkj : k = j := by simpa only [leafTag, marker, Sum.inr.injEq, Sum.inl.injEq] using ht
      rw [hkj]
      rfl
    | inr k =>
      rw [hx] at ht
      simp [leafTag, marker] at ht

private theorem branch_match_index_same {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (j k : Fin m) (h : (branch j).map e.toEmbedding = branch k) : j = k := by
  apply (marker_mem_branch_iff (n := n) j k).mp
  rw [← h]
  exact Finset.mem_map.mpr ⟨marker j, (marker_mem_branch_iff j j).mpr rfl,
    marker_fixed triple e tags j⟩

/-- **Map oriented sides by a leaf bijection.** Mapping on finite sets is injective.

Source: derived here. -/
def mapSides {n m : ℕ} (e : LeafId n m ≃ LeafId n m) :
    Finset (LeafId n m) ↪ Finset (LeafId n m) :=
  ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩

private theorem side_matches_allowed {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (i j : SideIndex n m) (h : mapSides e (nontrivialSide false i) = nontrivialSide true j) :
    i ∈ ((Finset.univ \ brokenBranches e).disjSum
      ((Finset.univ : Finset (Slot n m)).disjSum (matchingCherries e))) := by
  classical
  have hc := congrArg Finset.card h
  change ((nontrivialSide false i).map e.toEmbedding).card = (nontrivialSide true j).card at hc
  rw [Finset.card_map] at hc
  rcases i with a | s | x
  · apply Finset.inl_mem_disjSum.mpr
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hb
    have hbad := (brokenBranches_mem e a).mp hb
    rcases j with b | t | ⟨t, k⟩
    · change (branch a).map e.toEmbedding = branch b at h
      have hab := branch_match_index_same triple e tags a b h
      exact hbad (h.trans (congrArg (fun z : Fin m => branch (n := n) z) hab.symm))
    · simp only [nontrivialSide, branch_card, occurrence_card] at hc
      omega
    · simp only [nontrivialSide, branch_card, cherry_card] at hc
      omega
  · exact Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))
  · apply Finset.inr_mem_disjSum.mpr
    apply Finset.inr_mem_disjSum.mpr
    apply (matchingCherries_mem e x).mpr
    rcases x with ⟨s, i⟩
    rcases j with b | t | ⟨t, k⟩
    · simp only [nontrivialSide, branch_card, cherry_card] at hc
      omega
    · simp only [nontrivialSide, occurrence_card, cherry_card] at hc
      omega
    · exact ⟨(t, k), h⟩

private noncomputable def commonNontrivialSides {n m : ℕ} (e : LeafId n m ≃ LeafId n m) :
    Finset (Finset (LeafId n m)) := by
  classical
  exact (nontrivialSides false).map (mapSides e) ∩ nontrivialSides true

/-- **Disagreements in the nontrivial catalogue.** Map all source sides by the leaf bijection
before taking their symmetric difference with the target sides.

Source: derived here. -/
noncomputable def differingNontrivialSides {n m : ℕ} (e : LeafId n m ≃ LeafId n m) :
    Finset (Finset (LeafId n m)) := by
  classical
  exact (nontrivialSides false).map (mapSides e) ∆ nontrivialSides true

private theorem commonNontrivialSide_card_le {n m : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (htriple : ∀ j, Function.Injective (triple j)) :
    (commonNontrivialSides e).card ≤
      (m - (brokenBranches e).card) + (n + 3 * m) +
        4 * (coveredElements triple (brokenBranches e)).card := by
  classical
  let C := commonNontrivialSides e
  let M := (Finset.univ \ brokenBranches e).disjSum
    ((Finset.univ : Finset (Slot n m)).disjSum (matchingCherries e))
  let f := fun i => mapSides e (nontrivialSide false i)
  have hC : C ⊆ M.image f := by
    intro s hs
    obtain ⟨hS, hT⟩ := Finset.mem_inter.mp hs
    obtain ⟨t, ht, hts⟩ := Finset.mem_map.mp hS
    obtain ⟨i, _, hit⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, hjs⟩ := Finset.mem_image.mp hT
    have hx : f i = s := by simpa only [f, hit] using hts
    exact Finset.mem_image.mpr ⟨i, side_matches_allowed triple e tags i j (hx.trans hjs.symm), hx⟩
  have hp (j : Fin m) (i : Fin 3) (h : triple j i ∉ coveredElements triple (brokenBranches e)) :
      (branch j).map e.toEmbedding = branch j := by
    by_contra hbad
    exact h (triple_mem_covered triple _ ((brokenBranches_mem e j).mpr hbad) i)
  have hch := matchingCherries_card_le triple e tags htriple _ hp
  have hle := (Finset.card_le_card hC).trans Finset.card_image_le
  change (commonNontrivialSides e).card ≤ M.card at hle
  simp only [M, Finset.card_disjSum, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Slot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle
  omega

/-- **Universal no-case bound for the split catalogue.** If a label-preserving matching is
within the catalogue budget, the broken slots form an exact triple cover.

Source: derived here. -/
theorem exactCover_of_catalogueBound {n m q : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (e : LeafId n m ≃ LeafId n m) (tags : ∀ v, leafTag triple (e v) = leafTag triple v)
    (htriple : ∀ j, Function.Injective (triple j)) (hn : n = 3 * q) (hsize : n ≤ 3 * m)
    (h : (differingNontrivialSides e).card ≤ 2 * (2 * (3 * m - n) + q)) :
    (brokenBranches e).card = q ∧
      ∀ i : Fin n, ∃! j, j ∈ brokenBranches e ∧ ∃ k, triple j k = i := by
  classical
  let A := (nontrivialSides false).map (mapSides e)
  let B : Finset (Finset (LeafId n m)) := nontrivialSides true
  let broken := brokenBranches e
  let covered := coveredElements triple broken
  have hA : A.card = m + 3 * (n + 3 * m) := by simp [A, nontrivialSides_card]
  have hB : B.card = A.card := by
    rw [hA]
    exact nontrivialSides_card true
  change (A ∆ B).card ≤ _ at h
  rw [symmDiff_card_eq_two_missing A B hB.symm] at h
  have hcard := Finset.card_sdiff_add_card_inter A B
  rw [hA] at hcard
  have hb := commonNontrivialSide_card_le triple e tags htriple
  change (A ∩ B).card ≤ (m - broken.card) + (n + 3 * m) + 4 * covered.card at hb
  have hcovered : covered.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (s := covered))
  have hbroken : broken.card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (s := broken))
  have hb' : broken.card + 4 * (n - covered.card) ≤ q := by omega
  let T := fun j : Fin m => (Finset.univ : Finset (Fin 3)).image (triple j)
  have ht (j : Fin m) (_ : j ∈ broken) : (T j).card = 3 := by
    simp [T, Finset.card_image_of_injective _ (htriple j)]
  have hfin : (Finset.univ \ ((broken.sigma T).image Sigma.snd)).card = n - covered.card := by
    unfold covered coveredElements
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hex := exactTripleCover_of_branchBound Finset.univ q T broken (by simpa using hn) ht
    (fun j _ => Finset.subset_univ (T j)) (by rw [hfin]; exact hb')
  refine ⟨hex.1, fun i => ?_⟩
  simpa only [T, Finset.mem_image, Finset.mem_univ, true_and] using hex.2 i (Finset.mem_univ i)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
