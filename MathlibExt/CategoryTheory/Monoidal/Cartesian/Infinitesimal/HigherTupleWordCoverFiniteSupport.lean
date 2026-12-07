/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFacetReconstruction
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite supports of higher-tuple word covers

Only the set of labels, not their order or multiplicities, matters for coverage.
The supports that occur are precisely the nonempty subsets of size at most `k + 1`.
It is enough to check maximal such supports.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

private theorem exists_word_with_support {n k : ℕ} (s : Finset (Fin n))
    (hs : s.Nonempty) (hc : s.card ≤ k + 1) :
    ∃ word : Fin (k + 1) → Fin n, ∀ j, j ∈ Set.range word ↔ j ∈ s := by
  classical
  obtain ⟨a, ha⟩ := hs
  let e : s ≃ Fin s.card := s.equivFinOfCardEq rfl
  let emb : Fin s.card ↪ Fin (k + 1) := Fin.castLEEmb hc
  let word := Function.extend emb e.symm (fun _ ↦ (⟨a, ha⟩ : s))
  refine ⟨fun i ↦ (word i).val, fun j ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact (word i).property
  · intro hj
    refine ⟨emb (e ⟨j, hj⟩), ?_⟩
    have h := emb.injective.extend_apply e.symm (fun _ ↦ (⟨a, ha⟩ : s)) (e ⟨j, hj⟩)
    exact congrArg Subtype.val (h.trans (e.symm_apply_apply ⟨j, hj⟩))

/-- Word coverage is equivalent to containing every possible nonempty word support in
some selector image. No containment condition is imposed on the empty set. -/
theorem coversWords_iff_finset_support {I : Type*} {arity : I → ℕ} {n k : ℕ}
    (label : ∀ i, Fin (arity i) → Fin n) :
    CoversWords k label ↔ ∀ s : Finset (Fin n), s.Nonempty → s.card ≤ k + 1 →
      ∃ i, (↑s : Set (Fin n)) ⊆ Set.range (label i) := by
  classical
  constructor
  · intro cover s hs hc
    obtain ⟨word, hw⟩ := exists_word_with_support s hs hc
    obtain ⟨i, localWord, he⟩ := cover word
    refine ⟨i, fun j hj ↦ ?_⟩
    obtain ⟨t, rfl⟩ := (hw j).2 hj
    exact ⟨localWord t, he t⟩
  · intro cover word
    let s := Finset.univ.image word
    have mem (t : Fin (k + 1)) : word t ∈ s :=
      Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have hc : s.card ≤ k + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := Finset.univ) (f := word))
    obtain ⟨i, hi⟩ := cover s ⟨word 0, mem 0⟩ hc
    have hit (t : Fin (k + 1)) : ∃ a, label i a = word t := hi (mem t)
    choose localWord h using hit
    exact ⟨i, localWord, h⟩

/-- It suffices to test nonempty subsets of cardinality `min n (k + 1)`.
For small positive arity this means testing the full label set. For zero arity the
condition is vacuous, even for an empty family of selectors. -/
theorem coversWords_iff_maximal_support {I : Type*} {arity : I → ℕ} {n k : ℕ}
    (label : ∀ i, Fin (arity i) → Fin n) :
    CoversWords k label ↔ ∀ s : Finset (Fin n), s.Nonempty → s.card = min n (k + 1) →
      ∃ i, (↑s : Set (Fin n)) ⊆ Set.range (label i) := by
  rw [coversWords_iff_finset_support]
  constructor
  · intro test s hs hc
    exact test s hs (hc.le.trans (min_le_right _ _))
  · intro test s hs hc
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hsn : s.card ≤ n := (Finset.card_le_card (Finset.subset_univ s)).trans_eq hcard
    obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ s) (le_min hsn hc)
      ((min_le_left n (k + 1)).trans_eq hcard.symm)
    obtain ⟨i, hi⟩ := test t (hs.mono hst) ht
    exact ⟨i, fun _ hj ↦ hi (hst hj)⟩

end CategoryTheory.higherInfinitesimalsTuple
