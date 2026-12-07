/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectivePi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# A genuine nonflat obstruction to tensor-product preservation

The coefficient module is the infinite direct sum of copies of F₂ over ℤ.
Every tensor in M⊗ℤ ℤ^ℕ has a uniform finite coefficient support after the
canonical product map. The diagonal sequence e_i does not have such support,
so that actual map is not surjective. The source and target are ordinary
module products; no completed coefficient isomorphism is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.TensorProduct.NonflatProductDiagonal

abbrev F := ZMod 2
abbrev M := ℕ →₀ F

def comparison : M ⊗[ℤ] (ℕ → ℤ) →ₗ[ℤ] (ℕ → M) :=
  TensorProduct.piScalarRightHom ℤ ℤ M ℕ

def diagonal : ℕ → M := fun i => Finsupp.single i 1

theorem uniform_support (t : M ⊗[ℤ] (ℕ → ℤ)) :
    ∃ s : Finset ℕ, ∀ i j, j ∉ s → comparison t i j = 0 := by
  induction t using TensorProduct.inductionOn with
  | zero =>
      refine ⟨∅, ?_⟩
      intro i j hj
      simp [comparison]
  | tmul m f =>
      refine ⟨m.support, ?_⟩
      intro i j hj
      have hm : m j = 0 := Finsupp.notMem_support_iff.mp hj
      simp [comparison, TensorProduct.piScalarRightHom_tmul, hm]
  | add t u ht hu =>
      obtain ⟨s, hs⟩ := ht
      obtain ⟨r, hr⟩ := hu
      refine ⟨s ∪ r, ?_⟩
      intro i j hj
      have hjs : j ∉ s := fun h => hj (Finset.mem_union_left r h)
      have hjr : j ∉ r := fun h => hj (Finset.mem_union_right s h)
      simp only [map_add, Pi.add_apply, Finsupp.add_apply, hs i j hjs, hr i j hjr, add_zero]

theorem diagonal_not_in_range : diagonal ∉ LinearMap.range comparison := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := uniform_support t
  obtain ⟨i, hi⟩ := Infinite.exists_not_mem_finset s
  have h := hs i i hi
  rw [ht] at h
  have he : (1 : F) = 0 := by simpa [diagonal] using h
  exact one_ne_zero he

theorem comparison_not_surjective : ¬ Function.Surjective comparison := by
  intro h
  obtain ⟨t, ht⟩ := h diagonal
  exact diagonal_not_in_range ⟨t, ht⟩

theorem coefficient_nonflat : ¬ Module.Flat ℤ M := by
  intro h
  letI : Module.Flat ℤ M := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun m : M => (2 : ℤ) • m) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : ℤ) • (Finsupp.single 0 (1 : F) : M) = (2 : ℤ) • (0 : M) := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  have h0 : (Finsupp.single 0 (1 : F) : M) = 0 := hi h2
  have he := congrArg (fun m : M => m 0) h0
  norm_num at he

example : ¬ Module.Flat ℤ M := coefficient_nonflat
example : ¬ Function.Surjective comparison := comparison_not_surjective
example : diagonal 137 137 = 1 := by simp [diagonal]
example : diagonal 137 ≠ 0 := by
  intro h
  have he := congrArg (fun m : M => m 137) h
  norm_num [diagonal] at he

end MathlibExtTest.TensorProduct.NonflatProductDiagonal
