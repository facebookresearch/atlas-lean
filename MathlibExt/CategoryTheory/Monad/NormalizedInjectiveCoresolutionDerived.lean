/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.NormalizedInjectiveCoresolutionMaps
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Derived functors computed by actual normalized adjunction coresolutions

Uniform injectivity of the actual F(T^n(M)) coefficient objects constructs the normalized
injective resolutions on every original M. Their literal coresolution maps compare with the
native chosen injective-resolution functor. For any additive H, their cohomology functor
computes H.rightDerived. Coefficient natural transformations commute with that comparison.
No exactness of H or compatibility certificate for the computed maps is an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe uC vC uD vD uE vE

namespace CategoryTheory.Monad

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F : C ⥤ D} {R : D ⥤ C}
  [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  (adj : F ⊣ R)
  (hD : ∀ M : C, ∀ n : ℕ, Injective (F.obj ((monadPow adj.toMonad n).obj M)))

/-- The actual normalized coresolution map satisfies the native degree-zero comparison. -/
@[reassoc]
theorem normalizedCoresolutionCoaugmentation_naturality_zero {M N : C} (f : M ⟶ N) :
    (adjunctionNormalizedInjectiveResolution adj M (hD M)).ι.f 0 ≫
        ((normalizedCoresolutionFunctor adj).map f).f 0 =
      f ≫ (adjunctionNormalizedInjectiveResolution adj N (hD N)).ι.f 0 := by
  have h := congrArg
    (fun g : (CochainComplex.single₀ C).obj M ⟶
      (normalizedCoresolutionFunctor adj).obj N => g.f 0)
    (adjunctionNormalizedInjectiveResolution_ι_comp_map adj f (hD M) (hD N))
  simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using! h

/-- The native chosen-resolution functor is isomorphic to the actual normalized coresolution
functor in the homotopy category. The original coresolution maps supply its naturality. -/
def chosenNormalizedCoresolutionFunctorIso :
    injectiveResolutions C ≅ normalizedCoresolutionFunctor adj ⋙
      HomotopyCategory.quotient C (ComplexShape.up ℕ) :=
  NatIso.ofComponents
    (fun M => (adjunctionNormalizedInjectiveResolution adj M (hD M)).iso)
    (fun {M N} f => InjectiveResolution.iso_hom_naturality f
      (adjunctionNormalizedInjectiveResolution adj M (hD M))
      (adjunctionNormalizedInjectiveResolution adj N (hD N))
      ((normalizedCoresolutionFunctor adj).map f)
      (normalizedCoresolutionCoaugmentation_naturality_zero adj hD f))

variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- Literal normalized coresolution maps compute the right-derived functor of an arbitrary
additive coefficient functor H. H need not preserve homology. -/
def normalizedCoresolutionRightDerivedIso (H : C ⥤ E) [H.Additive] (q : ℕ) :
    H.rightDerived q ≅ normalizedCoresolutionFunctor adj ⋙
      H.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) q :=
  NatIso.ofComponents
    (fun M => (adjunctionNormalizedInjectiveResolution adj M (hD M)).isoRightDerivedObj H q)
    (fun {M N} f => InjectiveResolution.isoRightDerivedObj_hom_naturality f
      (adjunctionNormalizedInjectiveResolution adj M (hD M))
      (adjunctionNormalizedInjectiveResolution adj N (hD N))
      ((normalizedCoresolutionFunctor adj).map f)
      (normalizedCoresolutionCoaugmentation_naturality_zero adj hD f) H q)

/-- The computation component is the native injective-resolution comparison. -/
@[simp]
theorem normalizedCoresolutionRightDerivedIso_hom_app (H : C ⥤ E) [H.Additive]
    (q : ℕ) (M : C) :
    (normalizedCoresolutionRightDerivedIso adj hD H q).hom.app M =
      ((adjunctionNormalizedInjectiveResolution adj M (hD M)).isoRightDerivedObj H q).hom := rfl

/-- Actual coefficient transformations commute with the computed right-derived comparison. -/
theorem normalizedCoresolutionRightDerivedIso_coefficient_naturality
    {H H' : C ⥤ E} [H.Additive] [H'.Additive] (α : H ⟶ H') (q : ℕ) :
    NatTrans.rightDerived α q ≫ (normalizedCoresolutionRightDerivedIso adj hD H' q).hom =
      (normalizedCoresolutionRightDerivedIso adj hD H q).hom ≫
        Functor.whiskerLeft (normalizedCoresolutionFunctor adj)
          (Functor.whiskerRight (α.mapHomologicalComplex (ComplexShape.up ℕ))
            (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) q)) := by
  ext M
  let I := adjunctionNormalizedInjectiveResolution adj M (hD M)
  change (NatTrans.rightDerived α q).app M ≫ (I.isoRightDerivedObj H' q).hom =
      (I.isoRightDerivedObj H q).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) q).map
          ((α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex)
  rw [InjectiveResolution.rightDerived_app_eq α I q]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Monad

end
