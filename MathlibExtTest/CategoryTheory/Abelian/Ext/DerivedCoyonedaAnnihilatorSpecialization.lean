/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Ext.EndpointAnnihilators
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda
public import MathlibExt.CategoryTheory.Preadditive.KilledBy
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Data.Int.GCD

/-!
# Integer annihilation as a specialization of endpoint ideals

The gcd annihilator of right-derived additive Coyoneda follows from the
endpoint-ideal theorem for native Ext and the canonical computed Ext
equivalence. Injective resolutions earn enough injectives, hence Ext in
the hom-set universe, before that equivalence is used. The original
category object and morphism universes remain independent, and no Ext
smallness or comparison isomorphism is added as an input hypothesis.

The source-only integer law is the case of target annihilator zero. The
coprime vanishing law follows when the gcd is one. This file demonstrates
the specialization without a second exported integer API.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite

namespace MathlibExtTest.DerivedCoyonedaAnnihilatorSpecialization

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]

private theorem enoughInjectivesOfResolutions : EnoughInjectives C where
  presentation X := by
    let J := injectiveResolution X
    refine ⟨{ J := J.cocomplex.X 0, injective := J.injective 0, f := J.ι.f 0, mono := ?_ }⟩
    exact mono_of_isLimit_fork J.isLimitKernelFork

private theorem cast_mem_end_annihilator {X : C} {m : ℕ} (hX : IsKilledBy X m) :
    (m : ℤ) ∈ Module.annihilator ℤ (X ⟶ X) := by
  apply Module.mem_annihilator.mpr
  intro f
  simpa only [Nat.cast_smul_eq_nsmul] using hX.nsmul_hom_source f

example {X Y : C} {m n : ℕ} (hX : IsKilledBy X m) (hY : IsKilledBy Y n) (q : ℕ) :
    IsKilledBy (((preadditiveCoyoneda.obj (op X)).rightDerived q).obj Y)
      (Nat.gcd m n) := by
  haveI : EnoughInjectives C := enoughInjectivesOfResolutions
  haveI : HasExt.{v} C := hasExt_of_enoughInjectives.{v} C
  let F := preadditiveCoyoneda.obj (op X)
  let J := injectiveResolution Y
  let e := DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv X J q
  have hAnn := Abelian.Ext.end_annihilators_sup_le (R := ℤ) X Y q
  let extModule : Module ℤ (Abelian.Ext.{v} X Y q) :=
    Abelian.Ext.instModule (R := ℤ) (X := X) (Y := Y) (n := q)
  have hm : ∀ z : Abelian.Ext.{v} X Y q, m • z = 0 := by
    intro z
    have hmem : (m : ℤ) ∈ @Module.annihilator _ _ _ _ extModule :=
      hAnn (Ideal.mem_sup_left (cast_mem_end_annihilator hX))
    have hz := (@Module.mem_annihilator _ _ _ _ extModule).mp hmem z
    exact (@Nat.cast_smul_eq_nsmul _ _ _ _ extModule m z).symm.trans hz
  have hn : ∀ z : Abelian.Ext.{v} X Y q, n • z = 0 := by
    intro z
    have hmem : (n : ℤ) ∈ @Module.annihilator _ _ _ _ extModule :=
      hAnn (Ideal.mem_sup_right (cast_mem_end_annihilator hY))
    have hz := (@Module.mem_annihilator _ _ _ _ extModule).mp hmem z
    exact (@Nat.cast_smul_eq_nsmul _ _ _ _ extModule n z).symm.trans hz
  change Nat.gcd m n • (𝟙 ((F.rightDerived q).obj Y)) = 0
  apply AddCommGrpCat.ext
  intro z
  change Nat.gcd m n • z = 0
  apply e.injective
  rw [map_nsmul, map_zero]
  exact gcd_nsmul_eq_zero.mpr ⟨hm (e z), hn (e z)⟩

end MathlibExtTest.DerivedCoyonedaAnnihilatorSpecialization
