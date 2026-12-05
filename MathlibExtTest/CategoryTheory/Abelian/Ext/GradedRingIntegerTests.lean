/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveGradedRing
import MathlibExt.Algebra.Homology.HomotopyCategory.InjectiveGradedRingComparison
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A noncommuting control for graded-ring order

The two actual integer transvections act on the free rank-two integer module.
Their products send the preformed first basis vector to vectors with first coordinates
2 and 1. The native endomorphism embedding therefore gives noncommuting homogeneous
degree-zero Ext classes. The earned graded-ring comparison carries this control into
an actual native injective resolution. A second carrier at Ext universe 1 maps to the
same raw Hom universe 0.
-/

noncomputable section

open CategoryTheory Abelian CochainComplex HomComplex

private abbrev MC := ModuleCat.{0} ℤ
private abbrev PairZ := Fin 2 → ℤ
private def M : MC := ModuleCat.of ℤ PairZ

private def upperLinear : PairZ →ₗ[ℤ] PairZ where
  toFun x := ![x 0 + x 1, x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [smul_add]

private def lowerLinear : PairZ →ₗ[ℤ] PairZ where
  toFun x := ![x 0, x 0 + x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [smul_add]

private def upper : M ⟶ M := ModuleCat.ofHom upperLinear
private def lower : M ⟶ M := ModuleCat.ofHom lowerLinear
private def A : End M := End.of upper
private def B : End M := End.of lower
private def e₀ : PairZ := ![1, 0]

private theorem actual_ends_do_not_commute : A * B ≠ B * A := by
  intro h
  have h₀ := congrArg (fun f : End M => (f.asHom e₀) 0) h
  change (2 : ℤ) = 1 at h₀
  omega

private def α : ⨁ n : ℕ, Ext.{0} M M n := Ext.endToGradedRingHom A
private def β : ⨁ n : ℕ, Ext.{0} M M n := Ext.endToGradedRingHom B
private def I : InjectiveResolution M := InjectiveResolution.of M

example : A * B ≠ B * A := actual_ends_do_not_commute

example : α * β = DirectSum.of (fun n : ℕ => Ext.{0} M M n) 0
    (Ext.mk₀ (lower ≫ upper)) := by
  change DirectSum.of _ 0 (Ext.mk₀ upper) * DirectSum.of _ 0 (Ext.mk₀ lower) = _
  exact Ext.graded_mk₀_mul upper lower

example : β * α = DirectSum.of (fun n : ℕ => Ext.{0} M M n) 0
    (Ext.mk₀ (upper ≫ lower)) := by
  change DirectSum.of _ 0 (Ext.mk₀ lower) * DirectSum.of _ 0 (Ext.mk₀ upper) = _
  exact Ext.graded_mk₀_mul lower upper

example : (Ext.addEquiv₀ ((α * β) 0) e₀) 0 = 2 := by
  change (Ext.addEquiv₀
    ((DirectSum.of _ 0 (Ext.mk₀ upper) * DirectSum.of _ 0 (Ext.mk₀ lower)) 0) e₀) 0 = 2
  rw [Ext.graded_mk₀_mul]
  simp only [DirectSum.of_eq_same]
  change ((Ext.addEquiv₀ ((Ext.addEquiv₀ (X := M) (Y := M)).symm (lower ≫ upper))) e₀) 0 = 2
  rw [AddEquiv.apply_symm_apply]
  rfl

example : (Ext.addEquiv₀ ((β * α) 0) e₀) 0 = 1 := by
  change (Ext.addEquiv₀
    ((DirectSum.of _ 0 (Ext.mk₀ lower) * DirectSum.of _ 0 (Ext.mk₀ upper)) 0) e₀) 0 = 1
  rw [Ext.graded_mk₀_mul]
  simp only [DirectSum.of_eq_same]
  change ((Ext.addEquiv₀ ((Ext.addEquiv₀ (X := M) (Y := M)).symm (upper ≫ lower))) e₀) 0 = 1
  rw [AddEquiv.apply_symm_apply]
  rfl

example : α * β ≠ β * α := by
  intro h
  apply actual_ends_do_not_commute
  apply Ext.endToGradedRingHom_injective
  simpa only [α, β, map_mul] using h

example : I.gradedRingEquiv (α * β) ≠ I.gradedRingEquiv (β * α) := by
  intro h
  have h' := (I.gradedRingEquiv).injective h
  apply actual_ends_do_not_commute
  apply Ext.endToGradedRingHom_injective
  simpa only [α, β, map_mul] using h'

example : I.gradedRingHom (1 : ⨁ n : ℕ, Ext.{0} M M n) = 1 :=
  (I.gradedRingHom).map_one

example (σ : CohomologyClass I.cochainComplex I.cochainComplex (-1)) : σ = 0 :=
  I.endCohomologyClass_eq_zero_of_neg (by omega) σ

example (J : InjectiveResolution M) :
    I.modelGradedRingEquiv J (I.gradedRingEquiv (α * β)) ≠
      I.modelGradedRingEquiv J (I.gradedRingEquiv (β * α)) := by
  intro h
  have h' := (I.gradedRingEquiv).injective ((I.modelGradedRingEquiv J).injective h)
  apply actual_ends_do_not_commute
  apply Ext.endToGradedRingHom_injective
  simpa only [α, β, map_mul] using h'

example (J : InjectiveResolution M) :
    I.modelGradedRingHom J (1 : ⨁ n : ℤ, CohomologyClass I.cochainComplex I.cochainComplex n) = 1 :=
  (I.modelGradedRingHom J).map_one

example :
    letI := HasDerivedCategory.standard MC
    letI : HasExt.{1} MC := inferInstance
    let e : End M →+* ⨁ n : ℕ, Ext.{1} M M n := Ext.endToGradedRingHom
    I.gradedRingEquiv (e A * e B) ≠ I.gradedRingEquiv (e B * e A) := by
  letI := HasDerivedCategory.standard MC
  letI : HasExt.{1} MC := inferInstance
  let e : End M →+* ⨁ n : ℕ, Ext.{1} M M n := Ext.endToGradedRingHom
  have he : Function.Injective e := Ext.endToGradedRingHom_injective
  intro h
  apply actual_ends_do_not_commute
  apply he
  have h' := (I.gradedRingEquiv).injective h
  simpa only [map_mul] using h'
