/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

/-!
# The covering property of exchange closure operators

Let `cl` be an extensive, monotone, idempotent operator on sets with the Steinitz–MacLane exchange
property. If `x ∉ cl F`, then no closed set lies strictly between `cl F` and `cl (F ∪ {x})`: every
`G` with `cl F ⊆ cl G ⊆ cl (F ∪ {x})` has `cl G = cl F` or `cl G = cl (F ∪ {x})`. This is the
covering property underlying the geometric lattice of flats of a matroid.

## Main results

* `closure_eq_or_eq_of_exchange`
-/

@[expose] public section

/-- For an exchange closure operator `cl` and `x ∉ cl F`, every `G` with
`cl F ⊆ cl G ⊆ cl (F ∪ {x})` satisfies `cl F = cl G ∨ cl G = cl (F ∪ {x})`. -/
theorem closure_eq_or_eq_of_exchange {α : Type*} (cl : Set α → Set α)
  (cl_extensive : ∀ S : Set α, S ⊆ cl S)
  (cl_mono : ∀ S T : Set α, S ⊆ T → cl S ⊆ cl T)
  (cl_idem : ∀ S : Set α, cl (cl S) = cl S)
  (cl_exchange : ∀ (F : Set α) (x y : α), x ∈ cl (F ∪ {y}) → x ∉ cl F → y ∈ cl (F ∪ {x}))
  : ∀ (F : Set α) (x : α), x ∉ cl F →
    ∀ (G : Set α), cl F ⊆ cl G → cl G ⊆ cl (F ∪ {x}) →
    cl F = cl G ∨ cl G = cl (F ∪ {x}) := by
  intro F x hxF G hFG hGFx
  by_cases h : ∀ y, y ∈ cl G → y ∈ cl F
  · exact Or.inl (le_antisymm hFG h)
  · right
    push Not at h
    obtain ⟨y, hyG, hyF⟩ := h
    have hyFx : y ∈ cl (F ∪ {x}) := hGFx hyG
    have hxFy : x ∈ cl (F ∪ {y}) := cl_exchange F y x hyFx hyF
    have hFsubG : F ⊆ cl G := (cl_extensive F).trans hFG
    have hFysubG : F ∪ {y} ⊆ cl G := Set.union_subset hFsubG (Set.singleton_subset_iff.mpr hyG)
    have hclFy : cl (F ∪ {y}) ⊆ cl G := by rw [← cl_idem G]; exact cl_mono _ _ hFysubG
    have hxG : x ∈ cl G := hclFy hxFy
    have hFxsubG : F ∪ {x} ⊆ cl G := Set.union_subset hFsubG (Set.singleton_subset_iff.mpr hxG)
    exact le_antisymm hGFx (by rw [← cl_idem G]; exact cl_mono _ _ hFxsubG)
