/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.SuccessorResolutionSequence
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# Native zeroth cycles and the signed pair-resolution comparison

The actual zeroth-cycles functor is right adjoint to the native degree-zero
single-complex functor, so its finite-limit preservation is earned. Zeroth
cycles of I(V) identify with V⁰ by the original first projection. Under
this comparison, the actual pair-successor differential becomes −d_V.
No derived-functor, CE or infinity-page identification is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace CochainComplex

variable {R : Type uR} [Ring R]

/-- The original native zeroth-cycles functor. -/
abbrev zeroCyclesFunctor : CochainComplex (ModuleCat.{uM} R) ℕ ⥤ ModuleCat.{uM} R :=
  HomologicalComplex.shortComplexFunctor (ModuleCat.{uM} R) (.up ℕ) 0 ⋙
    ShortComplex.cyclesFunctor (ModuleCat.{uM} R)

/-- The native degree-zero single-complex maps are the actual maps
into the original cycles object, via its kernel universal property. -/
def singleZeroCyclesHomEquiv (X : ModuleCat.{uM} R)
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    ((CochainComplex.single₀ (ModuleCat.{uM} R)).obj X ⟶ V) ≃
      (X ⟶ (zeroCyclesFunctor (R := R)).obj V) where
  toFun f := V.liftCycles (f.f 0) 1 (CochainComplex.next ℕ 0)
    ((CochainComplex.fromSingle₀Equiv V X) f).property
  invFun g := (CochainComplex.fromSingle₀Equiv V X).symm
    ⟨g ≫ V.iCycles 0, by rw [Category.assoc, V.iCycles_d 0 1, comp_zero]⟩
  left_inv f := by
    apply (CochainComplex.fromSingle₀Equiv V X).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe,
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, HomologicalComplex.liftCycles_i]
  right_inv g := by
    apply (cancel_mono (V.iCycles 0)).mp
    simp only [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, HomologicalComplex.liftCycles_i]

/-- The zeroth-cycles functor is genuinely right adjoint to the native
single functor. Both naturality squares use the original cycles maps. -/
def singleZeroCyclesAdjunction : CochainComplex.single₀ (ModuleCat.{uM} R) ⊣
    zeroCyclesFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := singleZeroCyclesHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X V f g
        apply (CochainComplex.fromSingle₀Equiv V X').injective
        apply Subtype.ext
        simp only [singleZeroCyclesHomEquiv, CochainComplex.fromSingle₀Equiv_apply_coe,
          CochainComplex.fromSingle₀Equiv_symm_apply_f_zero, HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero, Category.assoc]
      homEquiv_naturality_right := by
        intro X V W f g
        apply (cancel_mono (W.iCycles 0)).mp
        simp only [singleZeroCyclesHomEquiv, zeroCyclesFunctor, Category.assoc,
          HomologicalComplex.comp_f, HomologicalComplex.liftCycles_i,
          HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.cyclesMap_i] }

/-- Right-adjointness of the actual native zeroth-cycles functor. -/
theorem zeroCyclesFunctor_isRightAdjoint : (zeroCyclesFunctor (R := R)).IsRightAdjoint :=
  ⟨⟨CochainComplex.single₀ (ModuleCat.{uM} R), ⟨singleZeroCyclesAdjunction⟩⟩⟩

/-- Its left-exactness follows from the earned native adjunction. -/
theorem zeroCyclesFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (zeroCyclesFunctor (R := R) :
      CochainComplex (ModuleCat.{uM} R) ℕ ⥤ ModuleCat.{uM} R) := by
  letI : (zeroCyclesFunctor (R := R) :
      CochainComplex (ModuleCat.{uM} R) ℕ ⥤ ModuleCat.{uM} R).IsRightAdjoint :=
    zeroCyclesFunctor_isRightAdjoint
  infer_instance

/-- The actual cycles functor is additive through native linear
short-complex cycles and the original short-complex functor. -/
theorem zeroCyclesFunctor_additive : (zeroCyclesFunctor (R := R)).Additive := by
  infer_instance

/-- The second component of every actual zeroth cycle of the pair
complex is zero, by its original outgoing differential. -/
theorem injectivePairComplex_iCycles_snd_zero
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (injectivePairComplex V).iCycles 0 ≫
      ModuleCat.ofHom (LinearMap.snd R (V.X 0) (V.X 1)) = 0 := by
  have h := (injectivePairComplex V).iCycles_d 0 1
  simp only [injectivePairComplex, CochainComplex.of_d] at h
  apply ModuleCat.hom_ext_iff.mpr
  refine LinearMap.ext (fun x => ?_)
  have hx := ConcreteCategory.congr_hom h x
  exact congrArg Prod.fst hx

/-- Zeroth cycles of the same actual pair complex are its original
zeroth module, with the original first projection as the forward map. -/
def zeroCyclesPairIso (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (zeroCyclesFunctor (R := R)).obj (injectivePairComplex V) ≅ V.X 0 where
  hom := (injectivePairComplex V).iCycles 0 ≫ injectivePairComplexFirst V 0
  inv := (injectivePairComplex V).liftCycles
    (ModuleCat.ofHom (LinearMap.inl R (V.X 0) (V.X 1))) 1 (CochainComplex.next ℕ 0)
    (by
      simp only [injectivePairComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext_iff.mpr
      exact LinearMap.ext (fun x => rfl))
  hom_inv_id := by
    apply (cancel_mono ((injectivePairComplex V).iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.liftCycles_i, Category.id_comp]
    apply ModuleCat.hom_ext_iff.mpr
    refine LinearMap.ext (fun x => ?_)
    apply Prod.ext rfl
    have h := ConcreteCategory.congr_hom (injectivePairComplex_iCycles_snd_zero V) x
    exact h.symm
  inv_hom_id := by
    rw [← Category.assoc, HomologicalComplex.liftCycles_i]
    apply ModuleCat.hom_ext_iff.mpr
    exact LinearMap.ext (fun x => rfl)

/-- The cycles/zeroth-module chart retains the original first projection. -/
@[simp]
theorem zeroCyclesPairIso_hom (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (zeroCyclesPairIso V).hom =
      (injectivePairComplex V).iCycles 0 ≫ injectivePairComplexFirst V 0 := rfl

/-- The same chart is natural for the actual pair-functor maps. -/
@[reassoc]
theorem zeroCyclesPairIso_naturality
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) :
    (zeroCyclesFunctor (R := R)).map ((injectivePairFunctor (R := R)).map f) ≫
        (zeroCyclesPairIso W).hom =
      (zeroCyclesPairIso V).hom ≫ f.f 0 := by
  change HomologicalComplex.cyclesMap ((injectivePairFunctor (R := R)).map f) 0 ≫
        ((injectivePairComplex W).iCycles 0 ≫ injectivePairComplexFirst W 0) =
      ((injectivePairComplex V).iCycles 0 ≫ injectivePairComplexFirst V 0) ≫ f.f 0
  rw [← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc,
    injectivePairFunctor_map_first, ← Category.assoc]

/-- Applying the actual native cycles functor to the pair-successor
differential gives the negative original degree-zero differential. This
is the first earned step of the alternating CE-resolution sign. -/
@[reassoc]
theorem zeroCyclesPairIso_successor_differential
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (zeroCyclesFunctor (R := R)).map
        (injectivePairComplexQuotient V ≫ injectivePairComplexInclusion (successorComplex V)) ≫
        (zeroCyclesPairIso (successorComplex V)).hom =
      (zeroCyclesPairIso V).hom ≫ -V.d 0 1 := by
  change HomologicalComplex.cyclesMap
      (injectivePairComplexQuotient V ≫ injectivePairComplexInclusion (successorComplex V)) 0 ≫
        ((injectivePairComplex (successorComplex V)).iCycles 0 ≫
          injectivePairComplexFirst (successorComplex V) 0) =
      ((injectivePairComplex V).iCycles 0 ≫ injectivePairComplexFirst V 0) ≫ -V.d 0 1
  rw [← Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.comp_f,
    Category.assoc, injectivePairComplexInclusion_first, Category.comp_id]
  apply ModuleCat.hom_ext_iff.mpr
  refine LinearMap.ext (fun x => ?_)
  change ((injectivePairComplex V).iCycles 0 x).2 -
      V.d 0 1 ((injectivePairComplex V).iCycles 0 x).1 =
    -V.d 0 1 ((injectivePairComplex V).iCycles 0 x).1
  have h := ConcreteCategory.congr_hom (injectivePairComplex_iCycles_snd_zero V) x
  change ((injectivePairComplex V).iCycles 0 x).2 = 0 at h
  rw [h, zero_sub]

end CochainComplex
