/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientIso
public import MathlibExt.Algebra.Homology.DerivedCategory.PlusHomologyFactors
public import MathlibExt.Algebra.Homology.DerivedCategory.TermwiseAcyclicComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.GrothendieckResolutionSupport
import Mathlib.Tactic

/-!
# Hyperderived readers of the original mapped injective resolution

For an injective resolution `I` of `X`, extend the original cochain complex `F(I)` by
zero to integer degrees. If `F` sends injective objects to `G`-acyclic objects, the native
right-derived unit for `G` is invertible on this bounded-below complex.

Its hyperderived homology identifies with `Rⁿ(F ⋙ G)(X)` through the original mapped
complex, the native extension coordinates and the chosen-resolution reader. The resulting
reader formula uses the original derived unit. No spectral-sequence page is specified here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory.InjectiveResolution

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable (F : C ⥤ D) [F.Additive]

private theorem mapped_cocomplex_extend_isStrictlyGE_zero
    {X : C} (I : InjectiveResolution X) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
      ComplexShape.embeddingUpNat).IsStrictlyGE 0 := by
  change (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
    ComplexShape.embeddingUpNat).IsStrictlySupported (ComplexShape.embeddingUpIntGE 0)
  refine ⟨fun i hi => ?_⟩
  exact ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).isZero_extend_X
    ComplexShape.embeddingUpNat i (fun n => by
      simpa [ComplexShape.embeddingUpNat, ComplexShape.embeddingUpIntGE] using hi n)

/-- The original mapped resolution as a bounded-below cochain complex, without
asserting that its terms are injective. -/
def mappedCochainPlus {X : C} (I : InjectiveResolution X) : CochainComplex.Plus D :=
  ⟨((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extend
    ComplexShape.embeddingUpNat, 0, mapped_cocomplex_extend_isStrictlyGE_zero F I⟩

/-- The original mapped cochain map, extended by zero. -/
def mappedCochainPlusMap {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) : mappedCochainPlus F I ⟶ mappedCochainPlus F J :=
  ObjectProperty.homMk (HomologicalComplex.extendMap
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ComplexShape.embeddingUpNat)

variable (G : D ⥤ E) [G.Additive]

/-- The homology of the original integer extension computes the ordinary composite
right derived functor through native extension and composition comparisons. -/
def mappedCompositeHomologyIso {X : C} (I : InjectiveResolution X) (n : ℕ) :
    ((G.mapCochainComplexPlus.obj (mappedCochainPlus F I)).obj).homology (n : ℤ) ≅
      ((F ⋙ G).rightDerived n).obj X :=
  HomologicalComplex.mapNonnegativeExtendHomologyIso G
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) n ≪≫
    (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℕ)).app I.cocomplex) ≪≫
    (I.isoRightDerivedObj (F ⋙ G) n).symm

/-- The ordinary composite reader is the original native resolution reader followed
by the inverse extension comparisons. -/
theorem mappedCompositeHomologyIso_inv_reader
    {X : C} (I : InjectiveResolution X) (n : ℕ) {U : E}
    (r : U ⟶ ((F ⋙ G).rightDerived n).obj X) :
    r ≫ (mappedCompositeHomologyIso F G I n).inv =
      r ≫ (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℕ)).inv.app I.cocomplex) ≫
        (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).extendHomologyIso
            ComplexShape.embeddingUpNat (by rfl)).inv ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) (n : ℤ)).map
          (HomologicalComplex.mapNonnegativeExtendIso G
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).inv := by
  simp [mappedCompositeHomologyIso, HomologicalComplex.mapNonnegativeExtendHomologyIso,
    Category.assoc]

/-- The ordinary composite comparison is natural under a lift between the original
injective resolutions. -/
theorem mappedCompositeHomologyIso_inv_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫ (mappedCompositeHomologyIso F G J n).inv =
      (mappedCompositeHomologyIso F G I n).inv ≫ HomologicalComplex.homologyMap
        (G.mapCochainComplexPlus.map (mappedCochainPlusMap F I J φ)).hom (n : ℤ) := by
  let P := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let HN := HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n
  let HZ := HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) (n : ℤ)
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)
  let rI := (I.isoRightDerivedObj (F ⋙ G) n).hom ≫ HN.map (e.inv.app I.cocomplex)
  let rJ := (J.isoRightDerivedObj (F ⋙ G) n).hom ≫ HN.map (e.inv.app J.cocomplex)
  let eI := HomologicalComplex.mapNonnegativeExtendHomologyIso G (P.obj I.cocomplex) n
  let eJ := HomologicalComplex.mapNonnegativeExtendHomologyIso G (P.obj J.cocomplex) n
  have hI : (mappedCompositeHomologyIso F G I n).inv = rI ≫ eI.inv := by
    simp [mappedCompositeHomologyIso, rI, eI, P, HN, e, Category.assoc]
  have hJ : (mappedCompositeHomologyIso F G J n).inv = rJ ≫ eJ.inv := by
    simp [mappedCompositeHomologyIso, rJ, eJ, P, HN, e, Category.assoc]
  have hn := composite_mapped_resolution_reader_naturality F G f I J φ hφ n
  change ((F ⋙ G).rightDerived n).map f ≫ rJ =
    rI ≫ HN.map ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (P.map φ)) at hn
  have he := HomologicalComplex.mapNonnegativeExtendHomologyIso_inv_naturality
    G (P.map φ) n
  change HN.map ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (P.map φ)) ≫ eJ.inv =
    eI.inv ≫ HZ.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap (P.map φ) ComplexShape.embeddingUpNat)) at he
  rw [hI, hJ]
  change ((F ⋙ G).rightDerived n).map f ≫ (rJ ≫ eJ.inv) =
    (rI ≫ eI.inv) ≫ HZ.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap (P.map φ) ComplexShape.embeddingUpNat))
  calc
    _ = (((F ⋙ G).rightDerived n).map f ≫ rJ) ≫ eJ.inv :=
      (Category.assoc _ _ _).symm
    _ = (rI ≫ HN.map ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map (P.map φ))) ≫
        eJ.inv := by rw [hn]
    _ = rI ≫ (eI.inv ≫ HZ.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap (P.map φ) ComplexShape.embeddingUpNat))) := by
      rw [Category.assoc, he]
    _ = _ := (Category.assoc _ _ _).symm

variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]

/-- Every term of the original mapped extension is `G`-acyclic under the
source-injective acyclicity hypothesis. -/
theorem rightDerived_isZero_mappedCochainPlus_terms
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (q : ℤ) (p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj ((mappedCochainPlus F I).obj.X q)) := by
  by_cases hq : 0 ≤ q
  · have hn : ComplexShape.embeddingUpNat.f q.toNat = q := by
      simpa [ComplexShape.embeddingUpNat] using Int.toNat_of_nonneg hq
    exact IsZero.of_iso (hA (I.cocomplex.X q.toNat) p)
      ((G.rightDerived (p + 1)).mapIso
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat hn))
  · exact (G.rightDerived (p + 1)).map_isZero
      (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).isZero_extend_X
        ComplexShape.embeddingUpNat q (fun n => by change (n : ℤ) ≠ q; omega))

/-- A square for the original integer cochain readers remains a square after
transport through the native hyperderived unit. The original reader maps may be noninvertible. -/
theorem mappedCochainPlus_hyperReader_naturality
    {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex) (n : ℤ) {U V : E} (g : U ⟶ V)
    (rI : U ⟶ (G.mapCochainComplexPlus.obj (mappedCochainPlus F I)).obj.homology n)
    (rJ : V ⟶ (G.mapCochainComplexPlus.obj (mappedCochainPlus F J)).obj.homology n)
    (hr : rI ≫ HomologicalComplex.homologyMap
        (G.mapCochainComplexPlus.map (mappedCochainPlusMap F I J φ)).hom n = g ≫ rJ) :
    rI ≫ (CochainComplex.Plus.homologyQIso
        (G.mapCochainComplexPlus.obj (mappedCochainPlus F I)) n).inv ≫
        (DerivedCategory.Plus.homologyFunctor E n).map
          (G.rightDerivedFunctorPlusUnit.app (mappedCochainPlus F I)) ≫
        (DerivedCategory.Plus.homologyFunctor E n).map
          (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map
            (mappedCochainPlusMap F I J φ))) =
      g ≫ rJ ≫ (CochainComplex.Plus.homologyQIso
        (G.mapCochainComplexPlus.obj (mappedCochainPlus F J)) n).inv ≫
        (DerivedCategory.Plus.homologyFunctor E n).map
          (G.rightDerivedFunctorPlusUnit.app (mappedCochainPlus F J)) := by
  let KI := mappedCochainPlus F I
  let KJ := mappedCochainPlus F J
  let ψ := mappedCochainPlusMap F I J φ
  let H := DerivedCategory.Plus.homologyFunctor E n
  let eI := CochainComplex.Plus.homologyQIso (G.mapCochainComplexPlus.obj KI) n
  let eJ := CochainComplex.Plus.homologyQIso (G.mapCochainComplexPlus.obj KJ) n
  have hc := CochainComplex.Plus.homologyQIso_inv_naturality (G.mapCochainComplexPlus.map ψ) n
  have hu := congrArg H.map (G.rightDerivedFunctorPlusUnit.naturality ψ)
  simp only [H.map_comp] at hu
  change H.map ((DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map ψ)) ≫
      H.map (G.rightDerivedFunctorPlusUnit.app KJ) =
    H.map (G.rightDerivedFunctorPlusUnit.app KI) ≫
      H.map (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map ψ)) at hu
  change HomologicalComplex.homologyMap (G.mapCochainComplexPlus.map ψ).hom n ≫ eJ.inv =
    eI.inv ≫ H.map ((DerivedCategory.Plus.Q (C := E)).map
      (G.mapCochainComplexPlus.map ψ)) at hc
  change rI ≫ eI.inv ≫ H.map (G.rightDerivedFunctorPlusUnit.app KI) ≫
      H.map (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map ψ)) =
    g ≫ rJ ≫ eJ.inv ≫ H.map (G.rightDerivedFunctorPlusUnit.app KJ)
  calc
    _ = rI ≫ eI.inv ≫
        (H.map (G.rightDerivedFunctorPlusUnit.app KI) ≫
          H.map (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map ψ))) :=
      by simp only [Category.assoc]
    _ = rI ≫ eI.inv ≫
        (H.map ((DerivedCategory.Plus.Q (C := E)).map (G.mapCochainComplexPlus.map ψ)) ≫
          H.map (G.rightDerivedFunctorPlusUnit.app KJ)) := by rw [← hu]
    _ = rI ≫
        (HomologicalComplex.homologyMap (G.mapCochainComplexPlus.map ψ).hom n ≫ eJ.inv) ≫
          H.map (G.rightDerivedFunctorPlusUnit.app KJ) := by
      simpa only [Category.assoc] using congrArg
        (fun m => rI ≫ m ≫ H.map (G.rightDerivedFunctorPlusUnit.app KJ)) hc.symm
    _ = (g ≫ rJ) ≫ eJ.inv ≫ H.map (G.rightDerivedFunctorPlusUnit.app KJ) := by
      simpa only [Category.assoc] using congrArg
        (fun m => m ≫ eJ.inv ≫ H.map (G.rightDerivedFunctorPlusUnit.app KJ)) hr
    _ = _ := by simp only [Category.assoc]

variable [PreservesFiniteLimits G]

/-- The native hyperderived homology of the original mapped resolution is the
ordinary right derived functor of the composite. -/
def originalHyperderivedCompositeIso
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).obj
        (G.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.Q (C := D)).obj (mappedCochainPlus F I))) ≅
      ((F ⋙ G).rightDerived n).obj X := by
  let K := mappedCochainPlus F I
  letI : IsIso (G.rightDerivedFunctorPlusUnit.app K) :=
    G.isIso_rightDerivedFunctorPlusUnit_of_termwise_acyclic K
      (rightDerived_isZero_mappedCochainPlus_terms F G hA I)
  exact ((DerivedCategory.Plus.homologyFunctor E (n : ℤ)).mapIso
    (asIso (G.rightDerivedFunctorPlusUnit.app K))).symm ≪≫
    CochainComplex.Plus.homologyQIso (G.mapCochainComplexPlus.obj K) (n : ℤ) ≪≫
    mappedCompositeHomologyIso F G I n

/-- The hyperderived reader is the original ordinary composite reader transported
through the native homology chart and the original right-derived unit. -/
theorem originalHyperderivedCompositeIso_inv_reader
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) (n : ℕ) {U : E}
    (r : U ⟶ ((F ⋙ G).rightDerived n).obj X) :
    r ≫ (originalHyperderivedCompositeIso F G hA I n).inv =
      r ≫ (mappedCompositeHomologyIso F G I n).inv ≫
        (CochainComplex.Plus.homologyQIso
          (G.mapCochainComplexPlus.obj (mappedCochainPlus F I)) (n : ℤ)).inv ≫
        (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
          (G.rightDerivedFunctorPlusUnit.app (mappedCochainPlus F I)) := by
  dsimp [originalHyperderivedCompositeIso]
  simp only [Category.assoc]

/-- The original degree-zero composite unit represents the same augmented
resolution class in the native hyperderived model. -/
theorem originalHyperderivedCompositeIso_zero_reader
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X : C} (I : InjectiveResolution X) :
    (F ⋙ G).toRightDerivedZero.app X ≫
        (originalHyperderivedCompositeIso F G hA I 0).inv =
      I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
        (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) 0).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℕ)).inv.app I.cocomplex) ≫
        (HomologicalComplex.mapNonnegativeExtendHomologyIso G
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 0).inv ≫
        (CochainComplex.Plus.homologyQIso
          (G.mapCochainComplexPlus.obj (mappedCochainPlus F I)) 0).inv ≫
        (DerivedCategory.Plus.homologyFunctor E 0).map
          (G.rightDerivedFunctorPlusUnit.app (mappedCochainPlus F I)) := by
  let r := (F ⋙ G).toRightDerivedZero.app X
  let HN := HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) 0
  let e := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℕ)
  let a := HomologicalComplex.mapNonnegativeExtendHomologyIso G
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) 0
  let c := CochainComplex.Plus.homologyQIso
    (G.mapCochainComplexPlus.obj (mappedCochainPlus F I)) 0
  let u := (DerivedCategory.Plus.homologyFunctor E 0).map
    (G.rightDerivedFunctorPlusUnit.app (mappedCochainPlus F I))
  have hz := composite_mapped_resolution_zero_reader F G I
  have hf : r ≫ (mappedCompositeHomologyIso F G I 0).inv =
      (r ≫ ((I.isoRightDerivedObj (F ⋙ G) 0).hom ≫
        HN.map (e.inv.app I.cocomplex))) ≫ a.inv := by
    simp [r, HN, e, a, mappedCompositeHomologyIso, Category.assoc]
  have ho : r ≫ (mappedCompositeHomologyIso F G I 0).inv =
      (I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
        HN.map (e.inv.app I.cocomplex)) ≫ a.inv := by
    rw [hf]
    exact congrArg (fun m => m ≫ a.inv) hz
  have hh := originalHyperderivedCompositeIso_inv_reader F G hA I 0 r
  change r ≫ (originalHyperderivedCompositeIso F G hA I 0).inv =
    I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
      HN.map (e.inv.app I.cocomplex) ≫ a.inv ≫ c.inv ≫ u
  calc
    _ = (r ≫ (mappedCompositeHomologyIso F G I 0).inv) ≫ c.inv ≫ u := by
      simpa only [Category.assoc] using hh
    _ = ((I.toRightDerivedZero' (F ⋙ G) ≫ (CochainComplex.isoHomologyπ₀ _).hom ≫
        HN.map (e.inv.app I.cocomplex)) ≫ a.inv) ≫ c.inv ≫ u := by rw [ho]
    _ = _ := by simp only [Category.assoc]

/-- The earned hyperderived comparison is natural for the actual original
resolution lift and ordinary composite-derived map. -/
theorem originalHyperderivedCompositeIso_inv_naturality
    (hA : ∀ (Y : C) [Injective Y] (p : ℕ),
      IsZero ((G.rightDerived (p + 1)).obj (F.obj Y)))
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) (n : ℕ) :
    ((F ⋙ G).rightDerived n).map f ≫
        (originalHyperderivedCompositeIso F G hA J n).inv =
      (originalHyperderivedCompositeIso F G hA I n).inv ≫
        (DerivedCategory.Plus.homologyFunctor E (n : ℤ)).map
          (G.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.Q (C := D)).map
            (mappedCochainPlusMap F I J φ))) := by
  have hc := mappedCompositeHomologyIso_inv_naturality F G f I J φ hφ n
  have hn := mappedCochainPlus_hyperReader_naturality F G I J φ (n : ℤ)
    (((F ⋙ G).rightDerived n).map f) (mappedCompositeHomologyIso F G I n).inv
    (mappedCompositeHomologyIso F G J n).inv hc.symm
  have hI := originalHyperderivedCompositeIso_inv_reader F G hA I n
    (𝟙 (((F ⋙ G).rightDerived n).obj X))
  have hJ := originalHyperderivedCompositeIso_inv_reader F G hA J n
    (𝟙 (((F ⋙ G).rightDerived n).obj Y))
  simp only [Category.id_comp] at hI hJ
  rw [hI, hJ]
  simpa only [Category.assoc] using hn.symm

end CategoryTheory.InjectiveResolution
