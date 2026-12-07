/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoCanonicalTransport
public import MathlibExt.Algebra.Homology.DerivedCategory.ShiftedUpperTruncationComparison
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The canonical filtration in literal cochain truncation maps

The canonical hypercohomology filtration is the image of the upper
smart-truncation inclusion, or equivalently the kernel of the complementary
lower smart-truncation projection. This file identifies these literal
cochain maps with the filtration of a bounded-below derived object.

The comparison uses the unit-compatible bounded-to-total isomorphism, the
existing cochain upper-truncation comparison, and the distinguished
truncation triangles in the bounded and full derived categories. Exactness
of the derived functor on triangles supplies the image/kernel equation;
the coefficient functor itself need only be additive.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Limits

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- An epimorphism has the full target as its image subobject. -/
theorem ceComparison_imageSubobject_eq_top_of_epi {X Y : D}
    (f : X ⟶ Y) [Epi f] : imageSubobject f = ⊤ := by
  simpa only [Subobject.mk_eq_top_of_isIso] using
    (Subobject.mk_eq_imageSubobject_of_mono f (𝟙 Y) (Category.comp_id f)).symm

/-- Epimorphic precomposition preserves the actual image subobject. -/
theorem ceComparison_imageSubobject_comp_epi {X Y Z : D}
    (e : X ⟶ Y) [Epi e] (f : Y ⟶ Z) :
    imageSubobject (e ≫ f) = imageSubobject f := by
  calc
    _ = imageSubobject ((e ≫ factorThruImageSubobject f) ≫ (imageSubobject f).arrow) := by
      rw [Category.assoc, imageSubobject_arrow_comp]
    _ = imageSubobject (imageSubobject f).arrow :=
      imageSubobject_comp_of_strongEpi _ _
    _ = Subobject.mk (imageSubobject f).arrow :=
      (Subobject.mk_eq_imageSubobject_of_mono (𝟙 _) (imageSubobject f).arrow
        (Category.id_comp _)).symm
    _ = imageSubobject f := Subobject.mk_arrow _

/-- Mapping an image along a monomorphism is the image of the same composite map. -/
theorem ceComparison_map_imageSubobject {X Y Z : D}
    (f : X ⟶ Y) (h : Y ⟶ Z) [Mono h] :
    (Subobject.map h).obj (imageSubobject f) = imageSubobject (f ≫ h) := by
  calc
    _ = (Subobject.map h).obj (Subobject.mk (imageSubobject f).arrow) := by
      rw [Subobject.mk_arrow]
    _ = Subobject.mk ((imageSubobject f).arrow ≫ h) := Subobject.map_mk _ _
    _ = _ := Subobject.mk_eq_imageSubobject_of_mono (factorThruImageSubobject f) _
      (by rw [← Category.assoc, imageSubobject_arrow_comp])

end CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "tp" => DerivedCategory.Plus.TStructure.t (C := C)
local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- The inclusion of the bounded derived category preserves the upper truncation
object through its mapped distinguished truncation triangle. -/
def upperTruncationIntoFullIso (K : Plus C) (q : ℤ) :
    PC.obj ((tp.truncLE q).obj K) ≅ (t.truncLE q).obj (PC.obj K) := by
  let T := PC.mapTriangle.obj ((tp.triangleLEGE q (q + 1) rfl).obj K)
  have hT : T ∈ distTriang (DerivedCategory C) :=
    PC.map_distinguished _ (tp.triangleLEGE_distinguished q (q + 1) rfl K)
  have h₃ : t.IsGE T.obj₃ (q + 1) := by
    change (PC.obj ((tp.truncGE (q + 1)).obj K)).IsGE (q + 1)
    infer_instance
  haveI : IsIso ((t.truncLE q).map (PC.map ((tp.truncLEι q).app K))) :=
    t.isIso₁_truncLE_map_of_isGE T hT q (q + 1) rfl h₃
  exact (asIso ((t.truncLEι q).app (PC.obj ((tp.truncLE q).obj K)))).symm ≪≫
    asIso ((t.truncLE q).map (PC.map ((tp.truncLEι q).app K)))

/-- The comparison retains the mapped upper-truncation inclusion. -/
@[reassoc]
theorem upperTruncationIntoFullIso_inclusion (K : Plus C) (q : ℤ) :
    (upperTruncationIntoFullIso K q).hom ≫ (t.truncLEι q).app (PC.obj K) =
      PC.map ((tp.truncLEι q).app K) := by
  change inv ((t.truncLEι q).app (PC.obj ((tp.truncLE q).obj K))) ≫
    (t.truncLE q).map (PC.map ((tp.truncLEι q).app K)) ≫
      (t.truncLEι q).app (PC.obj K) = _
  rw [Category.assoc, (t.truncLEι q).naturality, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "Q" => (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
local notation "qC" => HomotopyCategory.quotient C (.up ℤ)
local notation "LC" => (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
local notation "LD" => (DerivedCategory.Qh : HomotopyCategory D (.up ℤ) ⥤ DerivedCategory D)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ LD)
local notation "PC" => (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)
local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HT" => DerivedCategory.homologyFunctor D
local notation "tp" => DerivedCategory.Plus.TStructure.t (C := C)
local notation "t" => DerivedCategory.TStructure.t (C := C)

local instance : RF.IsTriangulated :=
  HomotopyCategory.KInjectiveResolution.totalRightDerived_isTriangulated C
    (F.mapHomotopyCategory (.up ℤ) ⋙ LD)

/-- Read the canonical total cohomology on the literal cochain localization. -/
def canonicalCochainInputCohomologyIso (A : CochainComplex C ℤ) (n : ℤ) :
    (HT n).obj (RF.obj (LC.obj (qC.obj A))) ≅ (HT n).obj (RF.obj (Q.obj A)) :=
  (HT n).mapIso (RF.mapIso ((DerivedCategory.quotientCompQhIso C).app A))

/-- The actual upper-truncation inclusion defines the cochain presentation of the filtration. -/
def canonicalCochainUpperFiltration (A : CochainComplex C ℤ) (n p : ℤ) :
    Subobject ((HT n).obj (RF.obj (Q.obj A))) :=
  imageSubobject ((HT n).map (RF.map (Q.map (A.ιTruncLE (n - p)))))

/-- The complementary actual lower smart-truncation projection. -/
def canonicalCochainLowerRestriction (A : CochainComplex C ℤ) (n p : ℤ) :
    (HT n).obj (RF.obj (Q.obj A)) ⟶
      (HT n).obj (RF.obj (Q.obj (A.truncGE (n - p + 1)))) :=
  (HT n).map (RF.map (Q.map (A.πTruncGE (n - p + 1))))

/-- The cochain filtration is the kernel of its complementary lower projection.
The cokernel in the truncation short exact sequence is compared by its actual quasi-isomorphism. -/
theorem canonicalCochainUpperFiltration_eq_kernel
    (A : CochainComplex C ℤ) (n p : ℤ) :
    F.canonicalCochainUpperFiltration A n p =
      kernelSubobject (F.canonicalCochainLowerRestriction A n p) := by
  let S := A.shortComplexTruncLE (n - p)
  let hS := A.shortComplexTruncLE_shortExact (n - p)
  let T := DerivedCategory.triangleOfSES hS
  have h := (HT n).map_distinguished_exact (RF.mapTriangle.obj T)
    (RF.map_distinguished T (DerivedCategory.triangleOfSES_distinguished hS))
  change (ShortComplex.mk ((HT n).map (RF.map (Q.map S.f)))
    ((HT n).map (RF.map (Q.map S.g))) _).Exact at h
  have hImg := (ShortComplex.exact_iff_image_eq_kernel _).1 h
  let v := A.shortComplexTruncLEX₃ToTruncGE (n - p) (n - p + 1) rfl
  have hv : IsIso ((HT n).map (RF.map (Q.map v))) := by infer_instance
  have hπ : F.canonicalCochainLowerRestriction A n p =
      (HT n).map (RF.map (Q.map S.g)) ≫ (HT n).map (RF.map (Q.map v)) := by
    rw [← (HT n).map_comp, ← RF.map_comp, ← Q.map_comp]
    rw [A.g_shortComplexTruncLEX₃ToTruncGE (n - p) (n - p + 1) rfl]
    rfl
  dsimp only [canonicalCochainUpperFiltration]
  rw [hπ, kernelSubobject_comp_mono]
  exact hImg

/-- The bounded upper truncation, read in the full category, is the literal cochain upper model. -/
def canonicalCochainUpperSourceIso (A : CochainComplex C ℤ)
    (b : ℤ) [A.IsGE b] (q : ℤ) :
    PC.obj ((tp.truncLE q).obj (boundedComplexDerivedPlus A b)) ≅ Q.obj (A.truncLE q) :=
  DerivedCategory.Plus.upperTruncationIntoFullIso (boundedComplexDerivedPlus A b) q ≪≫
    (t.truncLE q).mapIso ((DerivedCategory.quotientCompQhIso C).app A) ≪≫
      (CochainComplex.upperTruncationDerivedIso A q).symm

/-- Both upper models retain the original cochain inclusion and the original localization chart. -/
@[reassoc]
theorem canonicalCochainUpperSourceIso_inclusion (A : CochainComplex C ℤ)
    (b : ℤ) [A.IsGE b] (q : ℤ) :
    (canonicalCochainUpperSourceIso A b q).hom ≫ Q.map (A.ιTruncLE q) =
      PC.map ((tp.truncLEι q).app (boundedComplexDerivedPlus A b)) ≫
        (DerivedCategory.quotientCompQhIso C).hom.app A := by
  simp only [canonicalCochainUpperSourceIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [← CochainComplex.upperTruncationDerivedIso_inclusion A q]
  simp only [Iso.inv_hom_id_assoc]
  rw [(t.truncLEι q).naturality,
    DerivedCategory.Plus.upperTruncationIntoFullIso_inclusion_assoc]

/-- The transported bounded filtration is precisely the image of the literal
cochain smart-truncation inclusion, not merely an abstract isomorphic subobject. -/
theorem canonicalCochainUpperFiltration_eq_bounded_transport
    (A : CochainComplex C ℤ) (b : ℤ) [A.IsGE b] (n p : ℤ) :
    F.canonicalCochainUpperFiltration A n p =
      (Subobject.map (F.canonicalCochainInputCohomologyIso A n).hom).obj
        (F.boundedModelCanonicalFiltration (boundedComplexDerivedPlus A b) n p) := by
  let K := boundedComplexDerivedPlus A b
  let u := (tp.truncLEι (n - p)).app K
  let f := (HP n).map (F.rightDerivedFunctorPlus.map u)
  have hFil : F.rightDerivedFunctorPlusFiltration K n p = imageSubobject f := by
    simpa [f, u, rightDerivedFunctorPlusFiltration,
      rightDerivedFunctorPlusSpectralObject_stepToAbutment] using
      ((F.rightDerivedFunctorPlusSpectralObject K).stableIntervalImage_eq_kernel
        n ((n - p + 1 : ℤ) : EInt)).symm
  rw [F.boundedModelCanonicalFiltration_eq_map,
    ← Subobject.map_comp, hFil, ceComparison_map_imageSubobject]
  have hcomp : f ≫ (F.rightDerivedFunctorPlusTotalCohomologyIso K n).hom ≫
      (F.canonicalCochainInputCohomologyIso A n).hom =
      (F.rightDerivedFunctorPlusTotalCohomologyIso ((tp.truncLE (n - p)).obj K) n).hom ≫
        (HT n).map (RF.map (canonicalCochainUpperSourceIso A b (n - p)).hom) ≫
        (HT n).map (RF.map (Q.map (A.ιTruncLE (n - p)))) := by
    rw [← Category.assoc, F.rightDerivedFunctorPlusTotalCohomologyIso_naturality,
      Category.assoc]
    change _ ≫ (HT n).map (RF.map (PC.map u)) ≫
      (HT n).map (RF.map (DerivedCategory.quotientCompQhIso C).hom.app A) = _
    rw [← (HT n).map_comp, ← RF.map_comp,
      ← canonicalCochainUpperSourceIso_inclusion A b (n - p),
      RF.map_comp, (HT n).map_comp]
    simp only [Category.assoc]
  rw [hcomp]
  simp only [ceComparison_imageSubobject_comp_epi]
  rfl

end CategoryTheory.Functor
