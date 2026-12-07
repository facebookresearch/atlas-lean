/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemHolimCoefficientDescent

/-!
# Actual strict-limit Milnor rows on earned computational models

Degreewise lim-acyclicity and bounded system K-injectivity each earn the
original strict-limit-to-native-holim cohomology isomorphism. Transporting the
existing native Milnor row through that proved comparison gives a short exact
row for the actual strict-limit homology. Its left map is the original native
Milnor injection followed by the earned comparison inverse; its edge is the
original comparison followed by the actual native homology-limit edge.

Actual system cochain maps give row maps with the actual strict-limit homology
map in the middle. Coefficients on injective system models preserve their
actual transition sections and give a row map through the original native
Milnor coefficient map. No Milnor conclusion, computation isomorphism, or
coefficient/window chart is an input to these public constructors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemStrictMilnor

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

private def computeIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I)) (j : ℤ) :
    (InverseSystemInjectiveModels.strict I).homology j ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology j := by
  haveI := hI
  exact asIso (homologyMap (InverseSystemInjectiveModels.comparison I) j)

private def row (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I)) (i j : ℤ) (h : i + 1 = j) :
    ShortComplex C :=
  ShortComplex.mk
    (SequentialHolimDerivedMilnor.injection (InverseSystemInjectiveModels.tower I) i j h ≫
      (computeIso I hI j).inv)
    ((computeIso I hI j).hom ≫
      SequentialHolimDerivedMilnor.edge (InverseSystemInjectiveModels.tower I) i j h) (by
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        SequentialHolimDerivedMilnor.injection_edge_zero])

private def rowIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I)) (i j : ℤ) (h : i + 1 = j) :
    row I hI i j h ≅ SequentialHolimDerivedMilnor.shortComplex (InverseSystemInjectiveModels.tower I) i j h :=
  ShortComplex.isoMk (Iso.refl _) (computeIso I hI j) (Iso.refl _)
    (by simp only [row, Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by simp only [row, Category.comp_id])

private theorem row_shortExact (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I)) (i j : ℤ) (h : i + 1 = j) :
    (row I hI i j h).ShortExact :=
  ShortComplex.shortExact_of_iso (rowIso I hI i j h).symm
    (SequentialHolimDerivedMilnor.shortExact (InverseSystemInjectiveModels.tower I) i j h)

private theorem computeIso_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I))
    (hJ : QuasiIso (InverseSystemInjectiveModels.comparison J)) (j : ℤ) :
    homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a) j ≫
        (computeIso J hJ j).hom =
      (computeIso I hI j).hom ≫ homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap a)) j := by
  simpa only [computeIso, asIso_hom, homologyMap_comp] using
    congrArg (fun f => homologyMap f j) (InverseSystemInjectiveModels.comparison_naturality a)

private theorem computeIso_inv_naturality {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I))
    (hJ : QuasiIso (InverseSystemInjectiveModels.comparison J)) (j : ℤ) :
    (computeIso I hI j).inv ≫
        homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a) j =
      homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap a)) j ≫
        (computeIso J hJ j).inv := by
  apply (cancel_mono (computeIso J hJ j).hom).1
  rw [Category.assoc, computeIso_naturality]
  simp only [← Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp]

private def rowMap {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J)
    (hI : QuasiIso (InverseSystemInjectiveModels.comparison I))
    (hJ : QuasiIso (InverseSystemInjectiveModels.comparison J))
    (i j : ℤ) (h : i + 1 = j) : row I hI i j h ⟶ row J hJ i j h where
  τ₁ := SequentialCoefficient.derivedOne.map (sequentialHomologyTowerMap (InverseSystemInjectiveModels.towerMap a) i)
  τ₂ := homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a) j
  τ₃ := limMap (sequentialHomologyTowerMap (InverseSystemInjectiveModels.towerMap a) j)
  comm₁₂ := by
    simpa only [row, Category.assoc, computeIso_inv_naturality a hI hJ j] using
      congrArg (fun f => f ≫ (computeIso J hJ j).inv)
        (SequentialHolimDerivedMilnor.injection_naturality (InverseSystemInjectiveModels.towerMap a) i j h)
  comm₂₃ := by
    simp only [row]
    rw [← Category.assoc, computeIso_naturality, Category.assoc,
      SequentialHolimDerivedMilnor.edge_naturality]

/-- Actual lim-acyclic degrees earn the original comparison cohomology isomorphism. -/
def acyclicHomologyIso (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : InverseSystemAcyclicComputations.acyclicDegrees I) (j : ℤ) :
    (InverseSystemInjectiveModels.strict I).homology j ≅
      (sequentialHomotopyLimit (InverseSystemInjectiveModels.tower I)).homology j :=
  computeIso I (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic I hI) j

/-- The supported computation map is the original actual comparison homology map. -/
@[simp]
theorem acyclicHomologyIso_hom (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : InverseSystemAcyclicComputations.acyclicDegrees I) (j : ℤ) :
    (acyclicHomologyIso I hI j).hom = homologyMap (InverseSystemInjectiveModels.comparison I) j := rfl

/-- Actual lim-acyclic system degrees earn this strict-limit Milnor row. -/
def acyclicRow (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (hI : InverseSystemAcyclicComputations.acyclicDegrees I)
    (i j : ℤ) (h : i + 1 = j) : ShortComplex C :=
  row I (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic I hI) i j h

theorem acyclicRow_shortExact (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : InverseSystemAcyclicComputations.acyclicDegrees I) (i j : ℤ) (h : i + 1 = j) :
    (acyclicRow I hI i j h).ShortExact :=
  row_shortExact I (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic I hI) i j h

/-- Naturality uses the actual strict-limit homology map in the middle. -/
def acyclicRowMap {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J)
    (hI : InverseSystemAcyclicComputations.acyclicDegrees I)
    (hJ : InverseSystemAcyclicComputations.acyclicDegrees J) (i j : ℤ) (h : i + 1 = j) :
    acyclicRow I hI i j h ⟶ acyclicRow J hJ i j h :=
  rowMap a (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic I hI)
    (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic J hJ) i j h

@[simp]
theorem acyclicRowMap_middle {I J : CochainComplex (ℕᵒᵖ ⥤ C) ℤ} (a : I ⟶ J)
    (hI : InverseSystemAcyclicComputations.acyclicDegrees I)
    (hJ : InverseSystemAcyclicComputations.acyclicDegrees J) (i j : ℤ) (h : i + 1 = j) :
    (acyclicRowMap a hI hJ i j h).τ₂ =
      homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a) j := rfl

/-- Bounded K-injectivity is a distinct earned computation condition. -/
def kInjectiveRow (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) [K.obj.IsKInjective]
    (i j : ℤ) (h : i + 1 = j) : ShortComplex C :=
  row K.obj (InverseSystemAcyclicComputations.comparison_quasiIso_of_isKInjective K) i j h

theorem kInjectiveRow_shortExact (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) [K.obj.IsKInjective]
    (i j : ℤ) (h : i + 1 = j) : (kInjectiveRow K i j h).ShortExact :=
  row_shortExact K.obj (InverseSystemAcyclicComputations.comparison_quasiIso_of_isKInjective K) i j h

def kInjectiveRowMap {K L : CochainComplex.Plus (ℕᵒᵖ ⥤ C)} [K.obj.IsKInjective] [L.obj.IsKInjective]
    (a : K ⟶ L) (i j : ℤ) (h : i + 1 = j) : kInjectiveRow K i j h ⟶ kInjectiveRow L i j h :=
  rowMap a.hom (InverseSystemAcyclicComputations.comparison_quasiIso_of_isKInjective K)
    (InverseSystemAcyclicComputations.comparison_quasiIso_of_isKInjective L) i j h

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [EnoughInjectives D] [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  [HasDerivedCategory D] [HasDerivedCategory (ℕᵒᵖ ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ D) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

/-- The original native Milnor coefficient map acts on actual injective
system models and their earned coefficient lim-acyclic images. -/
def injectiveRowCoefficientMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [∀ n : ℤ, Injective (I.X n)]
    (i j : ℤ) (h : i + 1 = j) :
    (acyclicRow I (InverseSystemAcyclicComputations.acyclic_of_injective I) i j h).map G ⟶
      acyclicRow (InverseSystemDerivedCoefficients.mapped G I)
        (InverseSystemDerivedCoefficients.mapped_injective_acyclic G I) i j h :=
  (G.mapShortComplex.mapIso (rowIso I
    (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic I
      (InverseSystemAcyclicComputations.acyclic_of_injective I)) i j h)).hom ≫
    SequentialHolimMilnorCoefficients.map G (InverseSystemInjectiveModels.tower I) i j h ≫
    (rowIso (InverseSystemDerivedCoefficients.mapped G I)
      (InverseSystemAcyclicComputations.comparison_quasiIso_of_acyclic _
        (InverseSystemDerivedCoefficients.mapped_injective_acyclic G I)) i j h).inv

/-- Its middle map is exactly the old native coefficient Milnor map conjugated
by the two comparison isomorphisms earned on these actual system models. -/
@[simp]
theorem injectiveRowCoefficientMap_middle (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    [∀ n : ℤ, Injective (I.X n)] (i j : ℤ) (h : i + 1 = j) :
    (injectiveRowCoefficientMap G I i j h).τ₂ =
      G.map (homologyMap (InverseSystemInjectiveModels.comparison I) j) ≫
        (SequentialHolimMilnorCoefficients.map G (InverseSystemInjectiveModels.tower I) i j h).τ₂ ≫
        (acyclicHomologyIso (InverseSystemDerivedCoefficients.mapped G I)
          (InverseSystemDerivedCoefficients.mapped_injective_acyclic G I) j).inv := rfl

end Coefficients

end CochainComplex.InverseSystemStrictMilnor
