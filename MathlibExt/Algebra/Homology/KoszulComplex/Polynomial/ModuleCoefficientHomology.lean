/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.Polynomial.ExteriorCoefficientMaps
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Actual module-complex and homology maps for polynomial coefficient change

For a ring homomorphism `f : R →+* S`, coefficient change acts on the original polynomial
Koszul complex over `R`. The target is the original `S` complex restricted along
`MvPolynomial.map f`. Native universe lifting places both complexes in the same module
category, retaining the independent ring and variable heights. The component is the sealed
semilinear exterior coefficient map, lifted by `ULift`.

The native chain map induces a native homology map in every degree. Exact native lifting and
scalar restriction give the original-homology comparison charts used to normalize its source
and target. Cycle, homology projection and opcycle naturality retain their actual maps. The
degree-zero given augmentations read the original coefficient image under `f`.

Only lifting and scalar restriction are used. No flatness, coefficient injectivity or
isomorphism conclusion for the induced homology map is an input or a result here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace KoszulComplex

universe u v w

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S]
variable {I : Type v} [LinearOrder I]

local notation "Pᴿ" => MvPolynomial I R
local notation "Pˢ" => MvPolynomial I S
local notation "Vᴿ" => I →₀ Pᴿ
local notation "Vˢ" => I →₀ Pˢ
local notation "Uᴿ" => ModuleCat.uliftFunctor.{max u v w, max u v} Pᴿ
local notation "Uˢ" => ModuleCat.uliftFunctor.{max u v w, max w v} Pˢ
local notation "F" f => Uˢ ⋙ ModuleCat.restrictScalars.{max u v w} (MvPolynomial.map f)
local notation "Kᴿ" => (Uᴿ.mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (polynomialComplex (I := I) R)
local notation "Kˢ" f => ((F f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (polynomialComplex (I := I) S)

private theorem liftedPolynomial_d_succ (n : ℕ) :
    Kᴿ.d (n + 1) n = Uᴿ.map
      (ModuleCat.ofHom (differential Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X) n)) := by
  change Uᴿ.map ((complex Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X)).d (n + 1) n) = _
  rw [complex_d_succ]

private theorem restrictedPolynomial_d_succ (f : R →+* S) (n : ℕ) :
    (Kˢ f).d (n + 1) n = (F f).map
      (ModuleCat.ofHom (differential Pˢ Vˢ (finsuppFunctional Pˢ MvPolynomial.X) n)) := by
  change (F f).map ((complex Pˢ Vˢ (finsuppFunctional Pˢ MvPolynomial.X)).d (n + 1) n) = _
  rw [complex_d_succ]

/-- The actual module component from the lifted R model to the restricted lifted S model. -/
def polynomialModuleCoefficientComponent (f : R →+* S) (n : ℕ) :
    Kᴿ.X n ⟶ (Kˢ f).X n :=
  ModuleCat.ofHom (X := Kᴿ.X n) (Y := (Kˢ f).X n)
    { toFun := fun z => ULift.up (polynomialExteriorBaseMap f n z.down)
      map_add' := by
        intro z t
        change ULift.up (polynomialExteriorBaseMap f n (z.down + t.down)) =
          ULift.up (polynomialExteriorBaseMap f n z.down + polynomialExteriorBaseMap f n t.down)
        rw [map_add]
      map_smul' := by
        intro p z
        change ULift.up (polynomialExteriorBaseMap f n (p • z.down)) =
          ULift.up (MvPolynomial.map f p • polynomialExteriorBaseMap f n z.down)
        rw [polynomialExteriorBaseMap_smul] }

/-- The actual component retains the original exterior coefficient map and one universe lift. -/
@[simp]
theorem polynomialModuleCoefficientComponent_apply (f : R →+* S) (n : ℕ) (z : Kᴿ.X n) :
    (polynomialModuleCoefficientComponent f n).hom z =
      ULift.up (polynomialExteriorBaseMap f n z.down) := rfl

/-- The original exterior element has the same mapped value in the native module model. -/
theorem polynomialModuleCoefficientComponent_up (f : R →+* S) (n : ℕ)
    (z : (polynomialComplex (I := I) R).X n) :
    (polynomialModuleCoefficientComponent f n).hom (ULift.up z) =
      ULift.up (polynomialExteriorBaseMap f n z) := rfl

/-- Native module scalar restriction uses the actual mapped polynomial scalar. -/
theorem polynomialModuleCoefficientComponent_smul (f : R →+* S) (n : ℕ)
    (p : Pᴿ) (z : Kᴿ.X n) :
    ((polynomialModuleCoefficientComponent f n).hom (p • z)).down =
      MvPolynomial.map f p • ((polynomialModuleCoefficientComponent f n).hom z).down := by
  change polynomialExteriorBaseMap f n (p • z.down) =
    MvPolynomial.map f p • polynomialExteriorBaseMap f n z.down
  exact polynomialExteriorBaseMap_smul f n p z.down

/-- The original target exterior chart reads the native module component. -/
theorem polynomialModuleCoefficientComponent_repr (f : R →+* S) (n : ℕ) (z : Kᴿ.X n) :
    (polynomialExteriorBasis S n).repr ((polynomialModuleCoefficientComponent f n).hom z).down =
      polynomialCoefficientBaseMap f n ((polynomialExteriorBasis R n).repr z.down) := by
  rw [polynomialModuleCoefficientComponent_apply, ULift.down_up, polynomialExteriorBaseMap_repr]

/-- The actual native chain map between the lifted R complex and the restricted S complex. -/
def polynomialModuleCoefficientMap (f : R →+* S) : Kᴿ ⟶ Kˢ f :=
  ChainComplex.ofHom
    (polynomialModuleCoefficientComponent f)
    (fun n => by
      rw [liftedPolynomial_d_succ, restrictedPolynomial_d_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro z
      change ULift.up (differential Pˢ Vˢ (finsuppFunctional Pˢ MvPolynomial.X) n
          (polynomialExteriorBaseMap f (n + 1) z.down)) =
        ULift.up (polynomialExteriorBaseMap f n
          (differential Pᴿ Vᴿ (finsuppFunctional Pᴿ MvPolynomial.X) n z.down))
      rw [polynomialExteriorBaseMap_differential])

/-- Every native chain-map component is the actual restricted semilinear map. -/
theorem polynomialModuleCoefficientMap_f (f : R →+* S) (n : ℕ) :
    (polynomialModuleCoefficientMap (I := I) f).f n = polynomialModuleCoefficientComponent f n :=
  rfl

/-- The native successor square retains the literal differentials and mapped exterior element. -/
theorem polynomialModuleCoefficientMap_d_succ (f : R →+* S) (n : ℕ) (z : Kᴿ.X (n + 1)) :
    ((Kˢ f).d (n + 1) n).hom
        (((polynomialModuleCoefficientMap f).f (n + 1)).hom z) =
      ((polynomialModuleCoefficientMap f).f n).hom ((Kᴿ.d (n + 1) n).hom z) := by
  exact ConcreteCategory.congr_hom ((polynomialModuleCoefficientMap f).comm (n + 1) n) z

/-- Native homology of the actual two module models has the induced map in every degree. -/
def polynomialModuleCoefficientModelHomologyMap (f : R →+* S) (n : ℕ) :
    Kᴿ.homology n ⟶ (Kˢ f).homology n :=
  HomologicalComplex.homologyMap (polynomialModuleCoefficientMap f) n

/-- The original cycle inclusions retain the actual module component square. -/
@[reassoc]
theorem polynomialModuleCoefficientCycles_i (f : R →+* S) (n : ℕ) :
    HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n ≫ (Kˢ f).iCycles n =
      Kᴿ.iCycles n ≫ polynomialModuleCoefficientComponent f n := by
  simpa only [polynomialModuleCoefficientMap_f] using
    HomologicalComplex.cyclesMap_i (polynomialModuleCoefficientMap f) n

/-- A native cycle witness reads the original exterior coefficient image after its inclusion. -/
theorem polynomialModuleCoefficientCycles_reader (f : R →+* S) (n : ℕ) (z : Kᴿ.cycles n) :
    ((Kˢ f).iCycles n).hom
        ((HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n).hom z) =
      ULift.up (polynomialExteriorBaseMap f n ((Kᴿ.iCycles n).hom z).down) := by
  have h := ConcreteCategory.congr_hom (polynomialModuleCoefficientCycles_i f n) z
  change ((Kˢ f).iCycles n).hom
      ((HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n).hom z) =
    (polynomialModuleCoefficientComponent f n).hom ((Kᴿ.iCycles n).hom z) at h
  rw [polynomialModuleCoefficientComponent_apply] at h
  exact h

/-- Original opcycle representatives retain the actual module component map. -/
theorem polynomialModuleCoefficientOpcycles_reader (f : R →+* S) (n : ℕ) (z : Kᴿ.X n) :
    (HomologicalComplex.opcyclesMap (polynomialModuleCoefficientMap f) n).hom
        ((Kᴿ.pOpcycles n).hom z) =
      ((Kˢ f).pOpcycles n).hom (ULift.up (polynomialExteriorBaseMap f n z.down)) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.p_opcyclesMap (polynomialModuleCoefficientMap f) n) z
  change (HomologicalComplex.opcyclesMap (polynomialModuleCoefficientMap f) n).hom
      ((Kᴿ.pOpcycles n).hom z) =
    ((Kˢ f).pOpcycles n).hom (((polynomialModuleCoefficientMap f).f n).hom z) at h
  rw [polynomialModuleCoefficientMap_f, polynomialModuleCoefficientComponent_apply] at h
  exact h

/-- The native homology projection is natural for the actual model map in all degrees. -/
@[reassoc]
theorem polynomialModuleCoefficientModelHomology_π (f : R →+* S) (n : ℕ) :
    Kᴿ.homologyπ n ≫ polynomialModuleCoefficientModelHomologyMap f n =
      HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n ≫ (Kˢ f).homologyπ n := by
  change Kᴿ.homologyπ n ≫ HomologicalComplex.homologyMap (polynomialModuleCoefficientMap f) n = _
  exact HomologicalComplex.homologyπ_naturality (polynomialModuleCoefficientMap f) n

/-- The native homology inclusion is natural for the actual model map in all degrees. -/
@[reassoc]
theorem polynomialModuleCoefficientModelHomology_ι (f : R →+* S) (n : ℕ) :
    polynomialModuleCoefficientModelHomologyMap f n ≫ (Kˢ f).homologyι n =
      Kᴿ.homologyι n ≫ HomologicalComplex.opcyclesMap (polynomialModuleCoefficientMap f) n := by
  change HomologicalComplex.homologyMap (polynomialModuleCoefficientMap f) n ≫
    (Kˢ f).homologyι n = _
  exact HomologicalComplex.homologyι_naturality (polynomialModuleCoefficientMap f) n

/-- Exact native universe lifting gives the source original-homology comparison chart. -/
def polynomialModuleCoefficientSourceHomologyIso (_f : R →+* S) (n : ℕ) :
    Kᴿ.homology n ≅ Uᴿ.obj ((polynomialComplex (I := I) R).homology n) := by
  change (((polynomialComplex (I := I) R).sc n).map Uᴿ).homology ≅
    Uᴿ.obj (((polynomialComplex (I := I) R).sc n).homology)
  exact ((polynomialComplex (I := I) R).sc n).mapHomologyIso Uᴿ

/-- Exact lifting and scalar restriction give the target original-homology comparison chart. -/
def polynomialModuleCoefficientTargetHomologyIso (f : R →+* S) (n : ℕ) :
    (Kˢ f).homology n ≅ (F f).obj ((polynomialComplex (I := I) S).homology n) := by
  change (((polynomialComplex (I := I) S).sc n).map (F f)).homology ≅
    (F f).obj (((polynomialComplex (I := I) S).sc n).homology)
  exact ((polynomialComplex (I := I) S).sc n).mapHomologyIso (F f)

/-- The all-degree map between original homologies in the actual lifted/restricted models. -/
def polynomialModuleCoefficientHomologyMap (f : R →+* S) (n : ℕ) :
    Uᴿ.obj ((polynomialComplex (I := I) R).homology n) ⟶
      (F f).obj ((polynomialComplex (I := I) S).homology n) :=
  (polynomialModuleCoefficientSourceHomologyIso f n).inv ≫
    polynomialModuleCoefficientModelHomologyMap f n ≫
      (polynomialModuleCoefficientTargetHomologyIso f n).hom

/-- The normalized original-homology map retains its actual source and target charts. -/
@[reassoc]
theorem polynomialModuleCoefficientHomologyMap_chart (f : R →+* S) (n : ℕ) :
    (polynomialModuleCoefficientSourceHomologyIso f n).hom ≫
        polynomialModuleCoefficientHomologyMap f n =
      polynomialModuleCoefficientModelHomologyMap f n ≫
        (polynomialModuleCoefficientTargetHomologyIso f n).hom := by
  simp only [polynomialModuleCoefficientHomologyMap, Category.assoc, Iso.hom_inv_id_assoc]

/-- Native cycle representatives retain the normalized original-homology projection square. -/
@[reassoc]
theorem polynomialModuleCoefficientHomologyMap_π (f : R →+* S) (n : ℕ) :
    Kᴿ.homologyπ n ≫ (polynomialModuleCoefficientSourceHomologyIso f n).hom ≫
        polynomialModuleCoefficientHomologyMap f n =
      HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n ≫
        (Kˢ f).homologyπ n ≫ (polynomialModuleCoefficientTargetHomologyIso f n).hom := by
  rw [polynomialModuleCoefficientHomologyMap_chart,
    ← polynomialModuleCoefficientModelHomology_π_assoc]

/-- A native source cycle class has the original mapped representative in target homology. -/
theorem polynomialModuleCoefficientHomologyMap_cycle (f : R →+* S) (n : ℕ) (z : Kᴿ.cycles n) :
    (polynomialModuleCoefficientHomologyMap f n).hom
        ((polynomialModuleCoefficientSourceHomologyIso f n).hom.hom ((Kᴿ.homologyπ n).hom z)) =
      (polynomialModuleCoefficientTargetHomologyIso f n).hom.hom
        (((Kˢ f).homologyπ n).hom
          ((HomologicalComplex.cyclesMap (polynomialModuleCoefficientMap f) n).hom z)) := by
  exact ConcreteCategory.congr_hom (polynomialModuleCoefficientHomologyMap_π f n) z

/-- The normalized map retains the native homology inclusion and actual opcycle map. -/
@[reassoc]
theorem polynomialModuleCoefficientHomologyMap_ι (f : R →+* S) (n : ℕ) :
    polynomialModuleCoefficientHomologyMap f n ≫
        (polynomialModuleCoefficientTargetHomologyIso f n).inv ≫ (Kˢ f).homologyι n =
      (polynomialModuleCoefficientSourceHomologyIso f n).inv ≫ Kᴿ.homologyι n ≫
        HomologicalComplex.opcyclesMap (polynomialModuleCoefficientMap f) n := by
  simp only [polynomialModuleCoefficientHomologyMap, Category.assoc, Iso.hom_inv_id_assoc,
    polynomialModuleCoefficientModelHomology_ι]

/-- Native homology projection and inclusion retain the literal module component map. -/
@[reassoc]
theorem polynomialModuleCoefficientHomologyMap_π_ι (f : R →+* S) (n : ℕ) :
    Kᴿ.homologyπ n ≫ (polynomialModuleCoefficientSourceHomologyIso f n).hom ≫
        polynomialModuleCoefficientHomologyMap f n ≫
          (polynomialModuleCoefficientTargetHomologyIso f n).inv ≫ (Kˢ f).homologyι n =
      Kᴿ.iCycles n ≫ polynomialModuleCoefficientComponent f n ≫ (Kˢ f).pOpcycles n := by
  rw [polynomialModuleCoefficientHomologyMap_chart_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [polynomialModuleCoefficientModelHomology_π_assoc, HomologicalComplex.homology_π_ι,
    polynomialModuleCoefficientCycles_i_assoc]

/-- The actual target opcycle of a mapped native class reads the original exterior image. -/
theorem polynomialModuleCoefficientHomologyMap_opcycle (f : R →+* S) (n : ℕ)
    (z : Kᴿ.cycles n) :
    ((Kˢ f).homologyι n).hom
        ((polynomialModuleCoefficientTargetHomologyIso f n).inv.hom
          ((polynomialModuleCoefficientHomologyMap f n).hom
            ((polynomialModuleCoefficientSourceHomologyIso f n).hom.hom
              ((Kᴿ.homologyπ n).hom z)))) =
      ((Kˢ f).pOpcycles n).hom
        (ULift.up (polynomialExteriorBaseMap f n ((Kᴿ.iCycles n).hom z).down)) := by
  have h := ConcreteCategory.congr_hom (polynomialModuleCoefficientHomologyMap_π_ι f n) z
  change _ = ((Kˢ f).pOpcycles n).hom
    ((polynomialModuleCoefficientComponent f n).hom ((Kᴿ.iCycles n).hom z)) at h
  rw [polynomialModuleCoefficientComponent_apply] at h
  exact h

/-- All original-homology maps are module maps with the actual restricted target scalar action. -/
theorem polynomialModuleCoefficientHomologyMap_smul (f : R →+* S) (n : ℕ) (p : Pᴿ)
    (z : Uᴿ.obj ((polynomialComplex (I := I) R).homology n)) :
    (polynomialModuleCoefficientHomologyMap f n).hom (p • z) =
      MvPolynomial.map f p •
        (show Uˢ.obj ((polynomialComplex (I := I) S).homology n) from
          (polynomialModuleCoefficientHomologyMap f n).hom z) := by
  rw [map_smul]

/-- The actual constant-coefficient target morphism between the lifted/restricted modules. -/
def polynomialModuleCoefficientTargetMap (f : R →+* S) :
    Uᴿ.obj (polynomialTarget (I := I) R) ⟶ (F f).obj (polynomialTarget (I := I) S) :=
  ModuleCat.ofHom
    (X := Uᴿ.obj (polynomialTarget (I := I) R))
    (Y := (F f).obj (polynomialTarget (I := I) S))
    { toFun := fun z => ULift.up (ULift.up (f z.down.down))
      map_add' := by
        intro z t
        change ULift.up (ULift.up (f (z.down.down + t.down.down))) =
          ULift.up (ULift.up (f z.down.down + f t.down.down))
        rw [map_add]
      map_smul' := by
        intro p z
        change ULift.up (ULift.up (f (MvPolynomial.constantCoeff p * z.down.down))) =
          ULift.up (ULift.up
            (MvPolynomial.constantCoeff (MvPolynomial.map f p) * f z.down.down))
        rw [map_mul, MvPolynomial.constantCoeff_map] }

/-- The native target morphism retains both actual universe lifts and the original value f(r). -/
@[simp]
theorem polynomialModuleCoefficientTargetMap_apply (f : R →+* S)
    (z : Uᴿ.obj (polynomialTarget (I := I) R)) :
    (polynomialModuleCoefficientTargetMap f).hom z = ULift.up (ULift.up (f z.down.down)) := rfl

/-- Original coefficient values have the literal native target-module readout. -/
theorem polynomialModuleCoefficientTargetMap_up (f : R →+* S) (r : R) :
    (polynomialModuleCoefficientTargetMap f).hom (ULift.up (ULift.up r)) =
      ULift.up (ULift.up (f r)) := rfl

/-- The given degree-zero augmentation square is earned from the original exterior reader. -/
@[reassoc]
theorem polynomialModuleCoefficientMap_augmentation_zero (f : R →+* S) :
    (polynomialModuleCoefficientMap f).f 0 ≫
        (F f).map ((polynomialAugmentation (I := I) S).f 0) =
      Uᴿ.map ((polynomialAugmentation (I := I) R).f 0) ≫
        polynomialModuleCoefficientTargetMap f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro z
  change ULift.up (((polynomialAugmentation (I := I) S).f 0).hom
      (polynomialExteriorBaseMap f 0 z.down)) =
    ULift.up (ULift.up (f (((polynomialAugmentation (I := I) R).f 0).hom z.down).down))
  exact congrArg ULift.up (polynomialAugmentation_baseMap f z.down)

/-- The actual lifted degree-zero augmentation reads the original constant coefficient under f. -/
theorem polynomialModuleCoefficientMap_augmentation_reader (f : R →+* S) (z : Kᴿ.X 0) :
    ((F f).map ((polynomialAugmentation (I := I) S).f 0)).hom
        (((polynomialModuleCoefficientMap f).f 0).hom z) =
      ULift.up (ULift.up (f (MvPolynomial.constantCoeff
        (exteriorPower.zeroEquiv Pᴿ Vᴿ z.down)))) := by
  change ULift.up (((polynomialAugmentation (I := I) S).f 0).hom
      (polynomialExteriorBaseMap f 0 z.down)) = _
  rw [polynomialAugmentation_baseMap, polynomialAugmentation_apply, ULift.down_up]

/-- The actual original degree-zero word retains its literal coefficient f(r) in the target. -/
theorem polynomialModuleCoefficientMap_augmentation_word (f : R →+* S) (r : R) :
    ((F f).map ((polynomialAugmentation (I := I) S).f 0)).hom
        (((polynomialModuleCoefficientMap f).f 0).hom (ULift.up
          ((exteriorPower.zeroEquiv Pᴿ Vᴿ).symm (MvPolynomial.C r)))) =
      ULift.up (ULift.up (f r)) := by
  rw [polynomialModuleCoefficientMap_augmentation_reader, ULift.down_up,
    LinearEquiv.apply_symm_apply, MvPolynomial.constantCoeff_C]

end KoszulComplex
