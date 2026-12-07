/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoCoefficientTransport
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalTruncationEdges

/-!
# Bounded-model transport in canonical total hypercohomology

In a Grothendieck abelian source category, the bounded right-derived functor
and the restriction of the total right-derived functor are naturally
isomorphic, compatibly with their units. This comparison identifies the
cohomology maps induced by a localized quasi-isomorphism, and carries the
restriction-kernel filtration to canonical total hypercohomology.

The filtration here is the transported smart-truncation filtration. Its
inclusions are the original kernel inclusions followed by the unit-compatible
comparison. Its map and inverse therefore retain the actual page and graded
transport. The horizontal and vertical maps are the existing truncation edges
of canonical total hypercohomology. Coefficient transformations are transported
through the same comparison, including their literal cochain-unit square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "P" => F.rightDerivedFunctorPlus
local notation "R" => F.canonicalTotalRightDerivedOnPlus
local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HT" => DerivedCategory.homologyFunctor D
local notation "HC" => DerivedCategory.Plus.homologyFunctor C
local notation "δ" => F.rightDerivedFunctorPlusTotalCohomologyIso
local notation "Fil" => F.rightDerivedFunctorPlusFiltration

variable {K L : DerivedCategory.Plus C}

/-- Total hypercohomology of the given derived isomorphism, using the total functor's map. -/
def boundedModelCanonicalCohomologyIso (e : K ≅ L) (n : ℤ) :
    (HT n).obj (R.obj K) ≅ (HT n).obj (R.obj L) :=
  (HT n).mapIso (R.mapIso e)

@[simp]
theorem boundedModelCanonicalCohomologyIso_hom (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).hom = (HT n).map (R.map e.hom) := rfl

@[simp]
theorem boundedModelCanonicalCohomologyIso_inv (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).inv = (HT n).map (R.map e.inv) := rfl

/-- The total map equals the bounded map conjugated by the unit-compatible comparison. -/
theorem boundedModelCanonicalCohomologyIso_transport (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).hom =
      (δ K n).inv ≫ (HP n).map (P.map e.hom) ≫ (δ L n).hom :=
  F.canonicalTotalCohomologyMap_transport e.hom n

/-- The inverse total map uses the same comparison and the inverse bounded map. -/
theorem boundedModelCanonicalCohomologyIso_inverse_transport (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).inv =
      (δ L n).inv ≫ (HP n).map (P.map e.inv) ≫ (δ K n).hom :=
  F.canonicalTotalCohomologyMap_transport e.inv n

/-- The actual total cohomology maps make an identity round trip. -/
@[simp]
theorem boundedModelCanonicalCohomology_hom_inv (e : K ≅ L) (n : ℤ) :
    (HT n).map (R.map e.hom) ≫ (HT n).map (R.map e.inv) = 𝟙 ((HT n).obj (R.obj K)) :=
  (F.boundedModelCanonicalCohomologyIso e n).hom_inv_id

@[simp]
theorem boundedModelCanonicalCohomology_inv_hom (e : K ≅ L) (n : ℤ) :
    (HT n).map (R.map e.inv) ≫ (HT n).map (R.map e.hom) = 𝟙 ((HT n).obj (R.obj L)) :=
  (F.boundedModelCanonicalCohomologyIso e n).inv_hom_id

/-- The canonical filtration inclusion is the kernel inclusion followed by the comparison. -/
def boundedModelCanonicalFiltration (K : DerivedCategory.Plus C) (n p : ℤ) :
    Subobject ((HT n).obj (R.obj K)) :=
  Subobject.mk ((Fil K n p).arrow ≫ (δ K n).hom)

/-- The chosen subobject representative is identified with the original kernel object. -/
def boundedModelCanonicalFiltrationChart (K : DerivedCategory.Plus C) (n p : ℤ) :
    (Fil K n p : D) ≅ (F.boundedModelCanonicalFiltration K n p : D) :=
  (Subobject.underlyingIso ((Fil K n p).arrow ≫ (δ K n).hom)).symm

/-- The chart retains the literal kernel/comparison inclusion. -/
@[reassoc]
theorem boundedModelCanonicalFiltrationChart_arrow (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.boundedModelCanonicalFiltrationChart K n p).hom ≫
        (F.boundedModelCanonicalFiltration K n p).arrow = (Fil K n p).arrow ≫ (δ K n).hom :=
  Subobject.underlyingIso_arrow _

/-- Its inverse reads the same inclusion from the chosen representative. -/
@[reassoc]
theorem boundedModelCanonicalFiltrationChart_inv_arrow (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.boundedModelCanonicalFiltrationChart K n p).inv ≫
        ((Fil K n p).arrow ≫ (δ K n).hom) =
      (F.boundedModelCanonicalFiltration K n p).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

/-- This filtration is the image of the original subobject under the comparison isomorphism. -/
theorem boundedModelCanonicalFiltration_eq_map (K : DerivedCategory.Plus C) (n p : ℤ) :
    F.boundedModelCanonicalFiltration K n p = (Subobject.map (δ K n).hom).obj (Fil K n p) := by
  rw [← Subobject.mk_arrow (Fil K n p), Subobject.map_mk]
  rfl

/-- The actual smart-truncation restriction whose kernel defines the total filtration. -/
def boundedModelCanonicalRestriction (K : DerivedCategory.Plus C) (n p : ℤ) :
    (HT n).obj (R.obj K) ⟶
      (HT n).obj (R.obj
        ((DerivedCategory.Plus.TStructure.t.truncGE (n - p + 1)).obj K)) :=
  (HT n).map (R.map
    ((DerivedCategory.Plus.TStructure.t.truncGEπ (n - p + 1)).app K))

/-- The restriction square is the image of the literal smart-truncation naturality square. -/
@[reassoc]
theorem boundedModelCanonicalRestriction_naturality (f : K ⟶ L) (n p : ℤ) :
    (HT n).map (R.map f) ≫ F.boundedModelCanonicalRestriction L n p =
      F.boundedModelCanonicalRestriction K n p ≫ (HT n).map (R.map
        ((DerivedCategory.Plus.TStructure.t.truncGE (n - p + 1)).map f)) := by
  simpa only [boundedModelCanonicalRestriction, Functor.map_comp,
    Functor.comp_map, Functor.id_map] using
    congrArg (R ⋙ HT n).map
      ((DerivedCategory.Plus.TStructure.t.truncGEπ (n - p + 1)).naturality f)

/-- The transported subobject is literally the kernel of the canonical total restriction. -/
theorem boundedModelCanonicalFiltration_eq_kernel (K : DerivedCategory.Plus C) (n p : ℤ) :
    F.boundedModelCanonicalFiltration K n p =
      kernelSubobject (F.boundedModelCanonicalRestriction K n p) := by
  let c := n - p + 1
  let u := (DerivedCategory.Plus.TStructure.t.truncGEπ c).app K
  let g := (HP n).map (P.map u)
  let h := F.boundedModelCanonicalRestriction K n p
  have hδ : g ≫ (δ ((DerivedCategory.Plus.TStructure.t.truncGE c).obj K) n).hom =
      (δ K n).hom ≫ h :=
    F.rightDerivedFunctorPlusTotalCohomologyIso_naturality u n
  have hFil : Fil K n p = kernelSubobject g := by
    dsimp only [rightDerivedFunctorPlusFiltration, stableIntervalKernelFiltration]
    rw [F.rightDerivedFunctorPlusSpectralObject_abutmentRestriction K n c]
  have hk : Fil K n p = kernelSubobject ((δ K n).hom ≫ h) := by
    rw [hFil, ← hδ]
    exact (kernelSubobject_comp_mono g
      (δ ((DerivedCategory.Plus.TStructure.t.truncGE c).obj K) n).hom).symm
  change Subobject.mk ((Fil K n p).arrow ≫ (δ K n).hom) = kernelSubobject h
  rw [hk]
  exact Subobject.mk_eq_of_comm _ (kernelSubobjectIsoComp (δ K n).hom h)
    (kernelSubobjectIsoComp_hom_arrow (δ K n).hom h).symm

/-- The representative chart identifies the total filtration with this literal kernel object. -/
def boundedModelCanonicalKernelChart (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.boundedModelCanonicalFiltration K n p : D) ≅
      (kernelSubobject (F.boundedModelCanonicalRestriction K n p) : D) :=
  Subobject.isoOfEq _ _ (F.boundedModelCanonicalFiltration_eq_kernel K n p)

/-- Its inclusion equation uses the identity on the ambient total cohomology. -/
@[reassoc]
theorem boundedModelCanonicalKernelChart_arrow (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.boundedModelCanonicalKernelChart K n p).hom ≫
        (kernelSubobject (F.boundedModelCanonicalRestriction K n p)).arrow =
      (F.boundedModelCanonicalFiltration K n p).arrow :=
  Subobject.underlying_arrow _

/-- The actual kernel map transports between these canonical cohomology subobjects. -/
def boundedModelCanonicalFiltrationMap (f : K ⟶ L) (n p : ℤ) :
    (F.boundedModelCanonicalFiltration K n p : D) ⟶
      (F.boundedModelCanonicalFiltration L n p : D) :=
  (F.boundedModelCanonicalFiltrationChart K n p).inv ≫
    F.rightDerivedFunctorPlusFiltrationMap f n p ≫
      (F.boundedModelCanonicalFiltrationChart L n p).hom

/-- The canonical filtration map uses the total functor's actual cohomology map. -/
@[reassoc]
theorem boundedModelCanonicalFiltrationMap_arrow (f : K ⟶ L) (n p : ℤ) :
    F.boundedModelCanonicalFiltrationMap f n p ≫
        (F.boundedModelCanonicalFiltration L n p).arrow =
      (F.boundedModelCanonicalFiltration K n p).arrow ≫ (HT n).map (R.map f) := by
  simp only [boundedModelCanonicalFiltrationMap, Category.assoc,
    boundedModelCanonicalFiltrationChart_arrow,
    rightDerivedFunctorPlusFiltrationMap_arrow_assoc,
    rightDerivedFunctorPlusTotalCohomologyIso_naturality]
  simpa only [Category.assoc] using congrArg (fun a => a ≫ (HT n).map (R.map f))
    (F.boundedModelCanonicalFiltrationChart_inv_arrow K n p)

/-- The canonical restriction arrow square has the original total cohomology maps on both sides. -/
def boundedModelCanonicalRestrictionArrow (f : K ⟶ L) (n p : ℤ) :
    Arrow.mk (F.boundedModelCanonicalRestriction K n p) ⟶
      Arrow.mk (F.boundedModelCanonicalRestriction L n p) :=
  Arrow.homMk ((HT n).map (R.map f))
    ((HT n).map (R.map ((DerivedCategory.Plus.TStructure.t.truncGE (n - p + 1)).map f)))
    (F.boundedModelCanonicalRestriction_naturality f n p)

/-- In the literal kernel representatives, the transported filtration map is the actual kernel map
of the canonical smart-truncation square. -/
@[reassoc]
theorem boundedModelCanonicalFiltrationMap_kernel (f : K ⟶ L) (n p : ℤ) :
    F.boundedModelCanonicalFiltrationMap f n p ≫
        (F.boundedModelCanonicalKernelChart L n p).hom =
      (F.boundedModelCanonicalKernelChart K n p).hom ≫
        kernelSubobjectMap (F.boundedModelCanonicalRestrictionArrow f n p) := by
  apply (cancel_mono (kernelSubobject (F.boundedModelCanonicalRestriction L n p)).arrow).1
  simp only [Category.assoc, boundedModelCanonicalKernelChart_arrow,
    boundedModelCanonicalKernelChart_arrow_assoc, kernelSubobjectMap_arrow,
    boundedModelCanonicalFiltrationMap_arrow, boundedModelCanonicalRestrictionArrow,
    Arrow.homMk_left]

/-- The original kernel isomorphism transports the canonical filtration in both directions. -/
def boundedModelCanonicalFiltrationIso (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelCanonicalFiltration K n p : D) ≅
      (F.boundedModelCanonicalFiltration L n p : D) :=
  (F.boundedModelCanonicalFiltrationChart K n p).symm ≪≫
    F.boundedModelFiltrationIso e n p ≪≫ F.boundedModelCanonicalFiltrationChart L n p

@[simp]
theorem boundedModelCanonicalFiltrationIso_hom (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelCanonicalFiltrationIso e n p).hom =
      F.boundedModelCanonicalFiltrationMap e.hom n p := rfl

@[simp]
theorem boundedModelCanonicalFiltrationIso_inv (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelCanonicalFiltrationIso e n p).inv =
      F.boundedModelCanonicalFiltrationMap e.inv n p := rfl

/-- Canonical filtration transport makes a forward and backward round trip. -/
@[simp]
theorem boundedModelCanonicalFiltration_hom_inv (e : K ≅ L) (n p : ℤ) :
    F.boundedModelCanonicalFiltrationMap e.hom n p ≫
        F.boundedModelCanonicalFiltrationMap e.inv n p =
      𝟙 (F.boundedModelCanonicalFiltration K n p : D) :=
  (F.boundedModelCanonicalFiltrationIso e n p).hom_inv_id

/-- The canonical cohomology isomorphism carries each filtration subobject to its target. -/
theorem boundedModelCanonicalFiltration_map_eq (e : K ≅ L) (n p : ℤ) :
    (Subobject.map (F.boundedModelCanonicalCohomologyIso e n).hom).obj
        (F.boundedModelCanonicalFiltration K n p) =
      F.boundedModelCanonicalFiltration L n p := by
  calc
    _ = (Subobject.map (F.boundedModelCanonicalCohomologyIso e n).hom).obj
        (Subobject.mk (F.boundedModelCanonicalFiltration K n p).arrow) := by
      rw [Subobject.mk_arrow]
    _ = Subobject.mk ((F.boundedModelCanonicalFiltration K n p).arrow ≫
        (F.boundedModelCanonicalCohomologyIso e n).hom) := Subobject.map_mk _ _
    _ = _ := Subobject.mk_eq_of_comm _ (F.boundedModelCanonicalFiltrationIso e n p)
      (F.boundedModelCanonicalFiltrationMap_arrow e.hom n p).symm

/-- The horizontal canonical edge preserves the map of the input quasi-isomorphism. -/
@[reassoc]
theorem boundedModelCanonicalHorizontalEdge_transport (e : K ≅ L)
    [K.IsGE 0] [L.IsGE 0] (n : ℕ) :
    (F.rightDerived n).map ((HC 0).map e.hom) ≫ F.canonicalTotalHorizontalEdge n L =
      F.canonicalTotalHorizontalEdge n K ≫ (F.boundedModelCanonicalCohomologyIso e n).hom :=
  F.canonicalTotalHorizontalEdge_naturality n e.hom

/-- The inverse canonical transport preserves the reverse horizontal-edge square. -/
@[reassoc]
theorem boundedModelCanonicalHorizontalEdge_inverse (e : K ≅ L)
    [K.IsGE 0] [L.IsGE 0] (n : ℕ) :
    (F.rightDerived n).map ((HC 0).map e.inv) ≫ F.canonicalTotalHorizontalEdge n K =
      F.canonicalTotalHorizontalEdge n L ≫ (F.boundedModelCanonicalCohomologyIso e n).inv :=
  F.canonicalTotalHorizontalEdge_naturality n e.inv

/-- The canonical vertical edge square is the bounded vertical edge square through the comparison. -/
@[reassoc]
theorem boundedModelCanonicalVerticalEdge_transport (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).hom ≫ F.canonicalTotalVerticalEdge n L =
      F.canonicalTotalVerticalEdge n K ≫ F.map ((HC n).map e.hom) := by
  rw [F.boundedModelCanonicalCohomologyIso_transport,
    F.canonicalTotalVerticalEdge_transport n L, F.canonicalTotalVerticalEdge_transport n K]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [F.rightDerivedFunctorPlusVerticalEdge_naturality]

/-- The literal bounded coefficient unit transports through the same isomorphism. -/
@[reassoc]
theorem boundedComplexQuasiIso_canonicalUnit
    {A B : CochainComplex C ℤ} (f : A ⟶ B) [QuasiIso f]
    (b b' : ℤ) [A.IsGE b] [B.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫
        F.canonicalDerivedCoefficientCohomologyUnit B n =
      F.canonicalDerivedCoefficientCohomologyUnit A n ≫
        (F.boundedModelCanonicalCohomologyIso (boundedComplexQuasiIso f b b') n).hom := by
  change HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) n ≫
      F.canonicalDerivedCoefficientCohomologyUnit B n =
    F.canonicalDerivedCoefficientCohomologyUnit A n ≫
      (HT n).map (R.map (boundedComplexDerivedPlusMap f b b'))
  rw [← F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total B b' n,
    ← Category.assoc, F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_naturality,
    Category.assoc, F.rightDerivedFunctorPlusTotalCohomologyIso_naturality,
    ← Category.assoc, F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (τ : F ⟶ G)

local notation "PD" => (DerivedCategory.Plus.ι : DerivedCategory.Plus D ⥤ DerivedCategory D)
local notation "HT" => DerivedCategory.homologyFunctor D

/-- The unit-compatible bounded-to-total comparison transports the derived coefficient transformation. -/
def boundedModelCanonicalCoefficientTransformation :
    F.canonicalTotalRightDerivedOnPlus ⟶ G.canonicalTotalRightDerivedOnPlus :=
  F.rightDerivedFunctorPlusTotalIso.inv ≫
    whiskerRight τ.rightDerivedFunctorPlus PD ≫ G.rightDerivedFunctorPlusTotalIso.hom

/-- Its component has the literal bounded coefficient map between the two comparison charts. -/
@[simp]
theorem boundedModelCanonicalCoefficientTransformation_app (K : DerivedCategory.Plus C) :
    τ.boundedModelCanonicalCoefficientTransformation.app K =
      F.rightDerivedFunctorPlusTotalIso.inv.app K ≫
        PD.map (τ.rightDerivedFunctorPlus.app K) ≫ G.rightDerivedFunctorPlusTotalIso.hom.app K :=
  rfl

/-- The transported coefficient map retains the cochain units, including the actual termwise map. -/
@[reassoc]
theorem boundedModelCanonicalCoefficientTransformation_unit (K : CochainComplex.Plus C) :
    F.canonicalTotalRightDerivedComplexUnit K.obj ≫
        τ.boundedModelCanonicalCoefficientTransformation.app (DerivedCategory.Plus.Q.obj K) =
      PD.map (DerivedCategory.Plus.Q.map (τ.mapCochainComplexPlus.app K)) ≫
        G.canonicalTotalRightDerivedComplexUnit K.obj := by
  rw [← F.rightDerivedFunctorPlusTotalIso_nativeCochainUnit K]
  simp only [boundedModelCanonicalCoefficientTransformation_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  rw [← PD.map_comp_assoc, τ.rightDerivedFunctorPlus_fac_app, PD.map_comp,
    Category.assoc, G.rightDerivedFunctorPlusTotalIso_nativeCochainUnit]

/-- Cohomology of this coefficient transformation is natural for every bounded model map. -/
@[reassoc]
theorem boundedModelCanonicalCoefficientCohomology_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n : ℤ) :
    (HT n).map (F.canonicalTotalRightDerivedOnPlus.map f) ≫
        (HT n).map (τ.boundedModelCanonicalCoefficientTransformation.app L) =
      (HT n).map (τ.boundedModelCanonicalCoefficientTransformation.app K) ≫
        (HT n).map (G.canonicalTotalRightDerivedOnPlus.map f) := by
  rw [← (HT n).map_comp, τ.boundedModelCanonicalCoefficientTransformation.naturality,
    (HT n).map_comp]

/-- Coefficients commute with the canonical hypercohomology isomorphism of the model. -/
@[reassoc]
theorem boundedModelCanonicalCoefficientCohomologyIso_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso e n).hom ≫
        (HT n).map (τ.boundedModelCanonicalCoefficientTransformation.app L) =
      (HT n).map (τ.boundedModelCanonicalCoefficientTransformation.app K) ≫
        (G.boundedModelCanonicalCohomologyIso e n).hom :=
  τ.boundedModelCanonicalCoefficientCohomology_naturality e.hom n

/-- The canonical filtration coefficient map is the same kernel map in the two comparison charts. -/
def boundedModelCanonicalCoefficientFiltrationMap
    (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.boundedModelCanonicalFiltration K n p : D) ⟶
      (G.boundedModelCanonicalFiltration K n p : D) :=
  (F.boundedModelCanonicalFiltrationChart K n p).inv ≫
    τ.boundedModelCoefficientFiltrationMap K n p ≫
      (G.boundedModelCanonicalFiltrationChart K n p).hom

/-- Canonical filtration transport commutes with the given coefficient transformation. -/
@[reassoc]
theorem boundedModelCanonicalCoefficientFiltrationMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n p : ℤ) :
    F.boundedModelCanonicalFiltrationMap f n p ≫
        τ.boundedModelCanonicalCoefficientFiltrationMap L n p =
      τ.boundedModelCanonicalCoefficientFiltrationMap K n p ≫
        G.boundedModelCanonicalFiltrationMap f n p := by
  simp only [Functor.boundedModelCanonicalFiltrationMap,
    boundedModelCanonicalCoefficientFiltrationMap, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc, τ.boundedModelCoefficientFiltrationMap_naturality, Category.assoc]

end CategoryTheory.NatTrans
