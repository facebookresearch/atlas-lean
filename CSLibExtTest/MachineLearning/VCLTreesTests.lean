/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VCLTrees

/-!
# VCL tree tests

* A class with a single concept shatters no `1`-VCL tree of depth `1` and has no infinite VCL
  tree, so its VCL dimension is `0`; it still shatters the infinite `0`-VCL tree.
* The empty class has VCL dimension `0`.
* The class of all concepts on `ℕ` has an infinite VCL tree, infinite VCL dimension and an
  infinite Littlestone tree.
* The class of the two constant concepts on `ℕ` has VC dimension at most `1`, so it has no
  infinite VCL tree and VCL dimension at most its VC dimension.
* On a one-point domain, the class of both constant concepts shatters a `1`-VCL tree of depth `1`,
  read off main's depth-one Littlestone tree.
-/

namespace Cslib.MachineLearning.Littlestone

open Cslib.MachineLearning.PACLearning

-- A single concept cannot label the same point both ways.
private theorem not_setShatters_singleton_of_card_eq_one {X : Type*} (f : X → Bool) (W : Finset X)
    (hW : W.card = 1) : ¬ SetShatters ({f} : ConceptClass X Bool) ↑W := by
  intro hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hW
  obtain ⟨c, hc, hc1⟩ := hs ∅ (Set.empty_subset _)
  obtain ⟨c', hc', hc2⟩ := hs {a} (by simp)
  rw [Set.mem_singleton_iff] at hc hc'
  rw [hc] at hc1
  rw [hc'] at hc2
  have h1 : a ∈ f ⁻¹' {true} ∩ ↑({a} : Finset X) := by rw [hc2]; rfl
  rw [hc1] at h1
  exact h1

example (f : ℕ → Bool) : ¬ HasKVCLTree ({f} : ConceptClass ℕ Bool) 1 1 := by
  intro hT
  obtain ⟨W, hW, hs⟩ := hT.exists_setShatters (by simp)
  exact not_setShatters_singleton_of_card_eq_one f W hW hs

example (f : ℕ → Bool) : ¬ hasInfiniteVCLTree ({f} : ConceptClass ℕ Bool) := by
  intro hT
  obtain ⟨W, hW, hs⟩ := HasVCLTree.exists_setShatters hT 0 (by simp)
  exact not_setShatters_singleton_of_card_eq_one f W hW hs

example (f : ℕ → Bool) : vclDimension ({f} : ConceptClass ℕ Bool) = 0 := by
  rw [vclDimension_eq_zero_iff]
  intro hT
  obtain ⟨W, hW, hs⟩ := hT.exists_setShatters (by simp)
  exact not_setShatters_singleton_of_card_eq_one f W hW hs

example (f : ℕ → Bool) : HasKVCLTree ({f} : ConceptClass ℕ Bool) 0 ⊤ :=
  ⟨fun _ j => j.elim0, fun _ _ => ⟨f, rfl, fun _ j => j.elim0⟩⟩

example : vclDimension (∅ : ConceptClass ℕ Bool) = 0 := by
  rw [vclDimension_eq_zero_iff]
  rintro ⟨x, hx⟩
  obtain ⟨h, hh, -⟩ := hx [] (by simp)
  exact hh

example : hasInfiniteVCLTree (Set.univ : ConceptClass ℕ Bool) :=
  hasInfiniteVCLTree_univ

example : vclDimension (Set.univ : ConceptClass ℕ Bool) = ⊤ :=
  vclDimension_eq_top_of_hasInfiniteVCLTree hasInfiniteVCLTree_univ

example : HasKVCLTree (Set.univ : ConceptClass ℕ Bool) 5 ⊤ :=
  vclDimension_eq_top_iff.1 (vclDimension_eq_top_of_hasInfiniteVCLTree hasInfiniteVCLTree_univ) 5

example : hasInfiniteLittlestoneTree (Set.univ : ConceptClass ℕ Bool) :=
  hasInfiniteLittlestoneTree_of_hasInfiniteVCLTree hasInfiniteVCLTree_univ

-- The class of the two constant concepts on `ℕ` shatters no two points.
private theorem hasFiniteVCDim_constants :
    HasFiniteVCDim ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) := by
  refine hasFiniteVCDim_iff.2 ⟨1, fun W hs => ?_⟩
  by_contra hW
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < W.card by omega)
  obtain ⟨c, hc, hca⟩ := hs {a} (by simpa using ha)
  rcases hc with rfl | rfl
  · have hb' : b ∈ (fun _ : ℕ => true) ⁻¹' {true} ∩ ↑W := ⟨rfl, hb⟩
    rw [hca, Set.mem_singleton_iff] at hb'
    exact hab hb'.symm
  · have ha' : a ∈ ({a} : Set ℕ) := rfl
    rw [← hca] at ha'
    exact absurd ha'.1 (by simp)

example : ¬ hasInfiniteVCLTree ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) :=
  not_hasInfiniteVCLTree_of_hasFiniteVCDim hasFiniteVCDim_constants

example : vclDimension ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) ≤
    vcDim ({fun _ => true, fun _ => false} : ConceptClass ℕ Bool) :=
  vclDimension_le_vcDim hasFiniteVCDim_constants

example : HasKVCLTree ({fun _ => true, fun _ => false} : ConceptClass Unit Bool) 1 1 := by
  refine hasKVCLTree_one_iff.2 ⟨fun _ => (), fun y hy => ?_⟩
  rcases y with _ | ⟨b, _ | ⟨c, l⟩⟩
  · exact ⟨fun _ => true, Or.inl rfl, fun i => absurd i.isLt (by simp)⟩
  · refine ⟨fun _ => b, ?_, fun i => ?_⟩
    · cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by simpa using hi
      rfl
  · exfalso
    have hlen : (b :: c :: l).length ≤ 1 := by exact_mod_cast hy
    simp at hlen

end Cslib.MachineLearning.Littlestone
