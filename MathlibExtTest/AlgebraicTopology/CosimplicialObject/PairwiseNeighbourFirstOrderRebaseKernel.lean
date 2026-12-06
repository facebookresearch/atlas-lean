/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebaseKernel

/-!
The composite `σ 1 ≫ δ 0 : [3] → [3]` has vertex values `(1, 2, 2, 3)`.
Its kernel is the line on the signed difference of vertices 2 and 1. The displacement
of vertex 3 survives but acquires a negative coefficient at the image of vertex zero.
-/

noncomputable section

open CategoryTheory PairwiseNeighbour
open scoped Simplicial

namespace PairwiseNeighbourFirstOrderRebaseKernelTest

private abbrev Degree := ⦋3⦌
private abbrev collapse : Degree ⟶ ⦋2⦌ := SimplexCategory.σ 1
private abbrev omitZero : ⦋2⦌ ⟶ Degree := SimplexCategory.δ 0
private abbrev θ : Degree ⟶ Degree := collapse ≫ omitZero
private abbrev Vec := (Fin 3 × Unit) →₀ ℤ
private abbrev d (v : Fin 4) : Vec := displacementVector ℤ Unit Degree v ()
private abbrev signed : Vec := d 2 - d 1
private abbrev line := Submodule.span ℤ ({signed} : Set Vec)

example : ¬ Function.Injective θ.toOrderHom := by
  intro h
  exact (by decide : (1 : Fin 4) ≠ 2) (h (show θ.toOrderHom 1 = θ.toOrderHom 2 from rfl))

example : (0 : Fin 4) ∉ Set.range θ.toOrderHom := by
  rintro ⟨v, hv⟩
  fin_cases v <;> exact (by decide : ¬ _) hv

private theorem fiber_cases : ∀ v w : Fin 4, θ.toOrderHom v = θ.toOrderHom w →
    v = w ∨ (v = 2 ∧ w = 1) ∨ (v = 1 ∧ w = 2) := by decide

example : LinearMap.ker (rebaseLinear ℤ Unit θ) = line := by
  rw [ker_rebaseLinear_eq_span_fiberDifferences_of_hom ℤ Unit θ]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v, w, i, h, rfl⟩
    cases i
    rcases fiber_cases v w h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [sub_self]
      exact line.zero_mem
    · exact Submodule.subset_span (Set.mem_singleton signed)
    · have hd : signed ∈ line := Submodule.subset_span (Set.mem_singleton signed)
      rw [← neg_sub (d 2) (d 1)]
      exact line.neg_mem hd
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact Submodule.subset_span ⟨2, 1, (), rfl, rfl⟩

example : signed (0, ()) = -1 ∧ signed (1, ()) = 1 := by
  simp only [signed, Finsupp.sub_apply]
  change (Finsupp.single ((1 : Fin 3), ()) (1 : ℤ) (0, ()) -
      Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (0, ()) = -1) ∧
    (Finsupp.single ((1 : Fin 3), ()) (1 : ℤ) (1, ()) -
      Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (1, ()) = 1)
  simp

example : rebaseLinear ℤ Unit θ signed = 0 := by
  have h₁ : rebaseLinear ℤ Unit θ (d 1) = d 2 - d 1 :=
    rebaseLinear_displacementVector ℤ Unit θ 1 ()
  have h₂ : rebaseLinear ℤ Unit θ (d 2) = d 2 - d 1 :=
    rebaseLinear_displacementVector ℤ Unit θ 2 ()
  rw [signed, map_sub, h₂, h₁, sub_self]

private theorem survivor : rebaseLinear ℤ Unit θ (d 3) = d 3 - d 1 :=
  rebaseLinear_displacementVector ℤ Unit θ 3 ()

example : rebaseLinear ℤ Unit θ (d 3) (0, ()) = -1 ∧
    rebaseLinear ℤ Unit θ (d 3) (2, ()) = 1 := by
  rw [survivor]
  simp only [Finsupp.sub_apply]
  change (Finsupp.single ((2 : Fin 3), ()) (1 : ℤ) (0, ()) -
      Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (0, ()) = -1) ∧
    (Finsupp.single ((2 : Fin 3), ()) (1 : ℤ) (2, ()) -
      Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (2, ()) = 1)
  simp

example : (d 3) ∉ Submodule.span ℤ (fiberDisplacementDifferences ℤ Unit θ) := by
  rw [← ker_rebaseLinear_eq_span_fiberDifferences_of_hom ℤ Unit θ]
  intro hd
  have h := survivor
  rw [LinearMap.mem_ker.mp hd] at h
  have hcoeff := congrArg (fun x : Vec ↦ x (2, ())) h
  change (0 : Vec) (2, ()) = (d 3) (2, ()) - (d 1) (2, ()) at hcoeff
  change (0 : Vec) (2, ()) = Finsupp.single ((2 : Fin 3), ()) (1 : ℤ) (2, ()) -
    Finsupp.single ((0 : Fin 3), ()) (1 : ℤ) (2, ()) at hcoeff
  simp at hcoeff

example : rebaseLinear ℤ Unit omitZero (Finsupp.single ((1 : Fin 2), ()) 4) (2, ()) = 4 := by
  have hinj : Function.Injective omitZero.toOrderHom := SimplexCategory.mono_iff_injective.mp
    inferInstance
  rw [rebaseLinear_apply_of_injective ℤ Unit omitZero hinj 1 2 rfl ()]
  simp

end PairwiseNeighbourFirstOrderRebaseKernelTest
