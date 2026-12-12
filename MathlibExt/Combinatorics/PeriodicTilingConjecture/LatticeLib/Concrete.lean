/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.LatticeLib.Ascend
public import Mathlib.Data.List.GetD

/-!
# Lifting data for a finite abelian group

For a finite abelian group `G₀` we construct `LiftData` with `ι = Option (Option G₀)`: the
surjection `π₀ : ℤ^ι → G₀` sends the basis vector at `some (some g)` to `g` and the two other
basis vectors to `0`; the domino offsets are the vectors `± e_i` followed by `± v` for `v` in a
finite generating set of the kernel of `π₀` (which exists since `ℤ^ι` is a Noetherian
`ℤ`-module).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib

variable (G₀ : Type*) [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]

/-- The surjection `ℤ^(Option (Option G₀)) → G₀`, `v ↦ ∑ g, v (some (some g)) • g`. -/
def concreteπ : (Option (Option G₀) → ℤ) →+ G₀ where
  toFun v := ∑ g, v (some (some g)) • g
  map_zero' := by simp
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]

/-- A section of `concreteπ` sending `0` to `0`. -/
def concreteσ (g : G₀) : Option (Option G₀) → ℤ :=
  if g = 0 then 0 else Pi.single (some (some g)) 1

theorem concreteπ_σ (g : G₀) : concreteπ G₀ (concreteσ G₀ g) = g := by
  unfold concreteσ
  split_ifs with hg
  · simp [hg]
  · change ∑ g', (Pi.single (some (some g)) (1 : ℤ) : Option (Option G₀) → ℤ)
      (some (some g')) • g' = g
    rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne (by simpa using hb), zero_smul]
    · simp

theorem exists_kernel_generators : ∃ t : Set (Option (Option G₀) → ℤ), t.Finite ∧
    (∀ v ∈ t, concreteπ G₀ v = 0) ∧ ∀ ℓ, concreteπ G₀ ℓ = 0 → ℓ ∈ AddSubgroup.closure t := by
  obtain ⟨t, ht, hspan⟩ := Submodule.fg_def.mp
    (IsNoetherian.noetherian (LinearMap.ker (concreteπ G₀).toIntLinearMap))
  refine ⟨t, ht, fun v hv => ?_, fun ℓ hℓ => ?_⟩
  · have : v ∈ Submodule.span ℤ t := Submodule.subset_span hv
    rw [hspan] at this
    exact this
  have : ℓ ∈ Submodule.span ℤ t := by rw [hspan]; exact hℓ
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at this
  exact this

/-- A finite generating set of the kernel of `concreteπ`, as a list of non-zero vectors. -/
noncomputable def kernelGens : List (Option (Option G₀) → ℤ) :=
  ((exists_kernel_generators G₀).choose_spec.1.toFinset.toList).filter (· ≠ 0)

/-- The offsets `± e_i`. -/
noncomputable def boxOffsets : List (Option (Option G₀) → ℤ) :=
  (Finset.univ : Finset (Option (Option G₀))).toList.flatMap
    fun i => [Pi.single i 1, -Pi.single i 1]

/-- The offsets `± v` for `v` in the generating set of the kernel. -/
noncomputable def kerOffsets : List (Option (Option G₀) → ℤ) :=
  (kernelGens G₀).flatMap fun v => [v, -v]

/-- All domino offsets. -/
noncomputable def offsets : List (Option (Option G₀) → ℤ) := boxOffsets G₀ ++ kerOffsets G₀

theorem ne_zero_of_mem_offsets {v : Option (Option G₀) → ℤ} (hv : v ∈ offsets G₀) : v ≠ 0 := by
  simp only [offsets, List.mem_append, boxOffsets, kerOffsets, kernelGens, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_filter] at hv
  rcases hv with ⟨i, -, rfl | rfl⟩ | ⟨u, ⟨-, hu⟩, rfl | rfl⟩
  · simp [Pi.single_eq_zero_iff]
  · simp [Pi.single_eq_zero_iff]
  · simpa using hu
  · simpa using hu

theorem mem_kerOffsets_neg {v : Option (Option G₀) → ℤ} (hv : v ∈ kerOffsets G₀) :
    -v ∈ kerOffsets G₀ := by
  simp only [kerOffsets, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
  obtain ⟨u, hu, h | h⟩ := hv
  · exact ⟨u, hu, Or.inr (by rw [h])⟩
  · exact ⟨u, hu, Or.inl (by rw [h, neg_neg])⟩

theorem π_of_mem_kerOffsets {v : Option (Option G₀) → ℤ} (hv : v ∈ kerOffsets G₀) :
    concreteπ G₀ v = 0 := by
  have key : ∀ u ∈ kernelGens G₀, concreteπ G₀ u = 0 := by
    intro u hu
    simp only [kernelGens, List.mem_filter, Finset.mem_toList, Set.Finite.mem_toFinset] at hu
    exact (exists_kernel_generators G₀).choose_spec.2.1 u hu.1
  simp only [kerOffsets, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨u, hu, h | h⟩ := hv
  · rw [h]; exact key u hu
  · rw [h, map_neg, key u hu, neg_zero]

theorem getD_offsets_mem {k : ℕ} (hk : k < (offsets G₀).length) :
    (offsets G₀).getD k 0 ∈ offsets G₀ := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem exists_index_of_mem_boxOffsets {v : Option (Option G₀) → ℤ} (hv : v ∈ boxOffsets G₀) :
    ∃ k < (boxOffsets G₀).length, (offsets G₀).getD k 0 = v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨k, hk, by rw [offsets, List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk]⟩

theorem getD_offsets_mem_kerOffsets {k : ℕ} (h1 : (boxOffsets G₀).length ≤ k)
    (h2 : k < (offsets G₀).length) : (offsets G₀).getD k 0 ∈ kerOffsets G₀ := by
  have h3 : k - (boxOffsets G₀).length < (kerOffsets G₀).length := by
    simp only [offsets, List.length_append] at h2; omega
  rw [offsets, List.getD_append_right _ _ _ _ h1, List.getD_eq_getElem _ _ h3]
  exact List.getElem_mem h3

theorem exists_index_of_mem_kerOffsets {v : Option (Option G₀) → ℤ} (hv : v ∈ kerOffsets G₀) :
    ∃ k, (boxOffsets G₀).length ≤ k ∧ k < (offsets G₀).length ∧ (offsets G₀).getD k 0 = v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  refine ⟨(boxOffsets G₀).length + j, by omega, by simp [offsets]; omega, ?_⟩
  rw [offsets, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ hj]

theorem single_mem_boxOffsets (i : Option (Option G₀)) :
    Pi.single i 1 ∈ boxOffsets G₀ ∧ -Pi.single i 1 ∈ boxOffsets G₀ := by
  simp only [boxOffsets, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨i, Or.inl rfl⟩, ⟨i, Or.inr rfl⟩⟩

/-- The concrete lifting data for a finite abelian group `G₀`. -/
noncomputable def concreteData : LiftData (Option (Option G₀)) G₀ where
  i₀ := none
  i₁ := some none
  hi := by simp
  π₀ := concreteπ G₀
  σ₀ := concreteσ G₀
  hσ := concreteπ_σ G₀
  hσ0 := by simp [concreteσ]
  K := (offsets G₀).length
  n₁ := (boxOffsets G₀).length
  hn₁ := by simp [offsets]
  w k := (offsets G₀).getD k 0
  hw k hk := ne_zero_of_mem_offsets G₀ (getD_offsets_mem G₀ hk)
  hpos i := exists_index_of_mem_boxOffsets G₀ (single_mem_boxOffsets G₀ i).1
  hneg i := exists_index_of_mem_boxOffsets G₀ (single_mem_boxOffsets G₀ i).2
  hL k h1 h2 := π_of_mem_kerOffsets G₀ (getD_offsets_mem_kerOffsets G₀ h1 h2)
  hLneg k h1 h2 := exists_index_of_mem_kerOffsets G₀
    (mem_kerOffsets_neg G₀ (getD_offsets_mem_kerOffsets G₀ h1 h2))
  hgen ℓ hℓ := by
    refine (AddSubgroup.closure_le _).mpr ?_ ((exists_kernel_generators G₀).choose_spec.2.2 ℓ hℓ)
    intro x hx
    by_cases h0 : x = 0
    · rw [h0]; exact AddSubgroup.zero_mem _
    · apply AddSubgroup.subset_closure
      have hx' : x ∈ kerOffsets G₀ := by
        simp only [kerOffsets, kernelGens, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
          Set.Finite.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨x, ⟨hx, by simpa using h0⟩, Or.inl rfl⟩
      exact exists_index_of_mem_kerOffsets G₀ hx'

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib
