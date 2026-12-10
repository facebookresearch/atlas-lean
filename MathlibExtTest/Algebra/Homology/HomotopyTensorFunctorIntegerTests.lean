/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua; assistance: Codex
module

public import MathlibExt.Algebra.Homology.HomotopyCategory.TensorFunctor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Tactic.NormNum

/-!
# Tensoring nonidentity integer maps in the homotopy quotient

Multiplication by two and multiplication by three on the degree-zero
integer stalk give actual classes in the homotopy category. The exported
uncurried tensor bifunctor maps their pair to multiplication by six.

The native tensor unitor and stalk-homology isomorphism identify its
degree-zero homology with the integers. The identified generator has
output six. Tensoring with only the first map gives two, tensoring with
only the second gives three, and the zero input gives zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.ModuleTensor
open scoped TensorProduct

attribute [local instance] tensorHasMapBifunctorAt

namespace HomotopyTensorFunctorIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev H := HomotopyCategory C (.up ℤ)
private abbrev Z : C := ModuleCat.of ℤ ℤ

/-- The native tensor unit is the integer cochain stalk in degree zero. -/
private abbrev P : CochainComplex C ℤ := HomologicalComplex.tensorUnit C (.up ℤ)

private abbrev K : CochainComplex C ℤ := complexAt ℤ P P
private abbrev quotientFunctor := HomotopyCategory.quotient C (.up ℤ)
private abbrev homologyFunctor := HomotopyCategory.homologyFunctor C (.up ℤ) (0 : ℤ)

/-- Multiplication on the whole stalk complex, including its zero components. -/
private def multiply (n : ℕ) : P ⟶ P := n • 𝟙 P

/-- The actual uncurried homotopy bifunctor exported by the producer. -/
private def tensorFunctor : H × H ⥤ H :=
  CategoryTheory.Functor.uncurry.obj (tensorHomotopyBifunctor ℤ : H ⥤ H ⥤ H)

/-- Apply the bifunctor to the pair of quotient classes, before taking homology. -/
private def tensorClassMap (a b : ℕ) :
    quotientFunctor.obj K ⟶ quotientFunctor.obj K :=
  tensorFunctor.map
    (X := (quotientFunctor.obj P, quotientFunctor.obj P))
    (Y := (quotientFunctor.obj P, quotientFunctor.obj P))
    (quotientFunctor.map (multiply a), quotientFunctor.map (multiply b))

/-- The simultaneous-map theorem is used on the actual quotient-class pair. -/
private theorem tensorClassMap_eq (a b : ℕ) :
    tensorClassMap a b = quotientFunctor.map (mapAt ℤ (multiply a) (multiply b)) :=
  tensorHomotopyBifunctor_uncurry_map ℤ (multiply a) (multiply b)

/-- Tensor totalization multiplies the two integer scalar maps on every summand. -/
private theorem tensorMap_multiples (a b : ℕ) :
    mapAt ℤ (multiply a) (multiply b) = (a * b) • 𝟙 K := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change ((mapAt ℤ (multiply a) (multiply b)).f n).hom
      (mkAt ℤ P P p q n hpq x y) = (a * b) • mkAt ℤ P P p q n hpq x y
  rw [mapAt_mk]
  let t : P.X p →ₗ[ℤ] P.X q →ₗ[ℤ] TensorProduct ℤ (P.X p) (P.X q) :=
    TensorProduct.mk ℤ (P.X p) (P.X q)
  have hx : t (a • x) = a • t x := map_nsmul t x a
  have hy : (t x) (b • y) = b • (t x y) := map_nsmul (t x) y b
  have hxy : ((a • x) ⊗ₜ[ℤ] (b • y) : TensorProduct ℤ (P.X p) (P.X q)) =
      (a * b) • (x ⊗ₜ[ℤ] y) := by
    change t (a • x) (b • y) = (a * b) • t x y
    calc
      t (a • x) (b • y) = a • t x (b • y) := by
        have hv := congrArg
          (fun f : P.X q →ₗ[ℤ] TensorProduct ℤ (P.X p) (P.X q) => f (b • y)) hx
        simpa only [LinearMap.smul_apply] using hv
      _ = a • (b • t x y) :=
        congrArg (fun z : TensorProduct ℤ (P.X p) (P.X q) => a • z) hy
      _ = (a * b) • t x y := smul_smul a b (t x y)
  let ι : TensorProduct ℤ (P.X p) (P.X q) →ₗ[ℤ] K.X n :=
    (HomologicalComplex.ιMapBifunctor P P (ModuleCat.tensorBifunctorAt ℤ)
      (.up ℤ) p q n hpq).hom
  change ι ((a • x) ⊗ₜ[ℤ] (b • y)) = (a * b) • ι (x ⊗ₜ[ℤ] y)
  exact (congrArg ι hxy).trans (map_nsmul ι (x ⊗ₜ[ℤ] y) (a * b))

/-- The quotient-class map is multiplication by the product of the two scalars. -/
private theorem tensorClassMap_multiples (a b : ℕ) :
    tensorClassMap a b = (a * b) • 𝟙 (quotientFunctor.obj K) := by
  rw [tensorClassMap_eq, tensorMap_multiples, CategoryTheory.Functor.map_nsmul,
    quotientFunctor.map_id K]

/-- The native tensor unitor identifies the tensor of the two integer stalks. -/
private def tensorUnitIso : K ≅ P := by
  change HomologicalComplex.tensorObj P P ≅ P
  exact HomologicalComplex.leftUnitor P

/-- The integer stalk has its canonical degree-zero homology identification. -/
private def stalkHomologyIso : P.homology 0 ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso (.up ℤ) (0 : ℤ) (𝟙_ C)

/-- Homology of the quotient tensor object is identified through the native factorization. -/
private def tensorHomologyIso : homologyFunctor.obj (quotientFunctor.obj K) ≅ Z :=
  (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (0 : ℤ)).app K ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) (0 : ℤ)).mapIso tensorUnitIso ≪≫
      stalkHomologyIso

/-- The identified degree-zero homology generator. -/
private def generator : homologyFunctor.obj (quotientFunctor.obj K) :=
  tensorHomologyIso.inv.hom (1 : ℤ)

private theorem generator_coordinate : tensorHomologyIso.hom.hom generator = 1 :=
  ModuleCat.hom_inv_apply tensorHomologyIso (1 : ℤ)

private theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have hz : tensorHomologyIso.hom.hom generator = 0 := by rw [h, map_zero]
  exact one_ne_zero (generator_coordinate.symm.trans hz)

/-- The integer coordinate after the actual quotient-class tensor map and its homology map. -/
private def readout (a b : ℕ) : ℤ :=
  tensorHomologyIso.hom.hom ((homologyFunctor.map (tensorClassMap a b)).hom generator)

/-- Homology preserves the scalar action of the actual uncurried quotient-class map. -/
private theorem homologyMap_multiples (a b : ℕ) :
    homologyFunctor.map (tensorClassMap a b) =
      (a * b) • 𝟙 (homologyFunctor.obj (quotientFunctor.obj K)) := by
  rw [tensorClassMap_multiples, CategoryTheory.Functor.map_nsmul,
    homologyFunctor.map_id (quotientFunctor.obj K)]

private theorem readout_mul (a b : ℕ) : readout a b = (a * b : ℕ) := by
  unfold readout
  rw [homologyMap_multiples]
  change tensorHomologyIso.hom.hom ((a * b) • generator) = (a * b : ℕ)
  rw [map_nsmul, generator_coordinate]
  simp

/-- The quotient stalk homology identification detects nonidentity source classes. -/
private def quotientStalkHomologyIso : homologyFunctor.obj (quotientFunctor.obj P) ≅ Z :=
  (HomotopyCategory.homologyFunctorFactors C (.up ℤ) (0 : ℤ)).app P ≪≫ stalkHomologyIso

private theorem source_class_ne_identity (n : ℕ) (hn : n ≠ 1) :
    quotientFunctor.map (multiply n) ≠ 𝟙 (quotientFunctor.obj P) := by
  intro h
  have hh := congrArg (fun f => homologyFunctor.map f) h
  rw [multiply, CategoryTheory.Functor.map_nsmul, quotientFunctor.map_id P,
    CategoryTheory.Functor.map_nsmul, homologyFunctor.map_id (quotientFunctor.obj P)] at hh
  have hv := congrArg
    (fun f => quotientStalkHomologyIso.hom.hom
      (f.hom (quotientStalkHomologyIso.inv.hom (1 : ℤ)))) hh
  have hvalue : (n : ℤ) = 1 := by
    simpa [ModuleCat.hom_inv_apply] using hv
  exact hn (Int.ofNat_inj.mp hvalue)

/-- The tensor bifunctor's object is the quotient of the actual tensor total. -/
example : tensorFunctor.obj (quotientFunctor.obj P, quotientFunctor.obj P) =
    quotientFunctor.obj K := rfl

/-- Both source maps remain nonidentity after passage to the homotopy quotient. -/
example : quotientFunctor.map (multiply 2) ≠ 𝟙 (quotientFunctor.obj P) ∧
    quotientFunctor.map (multiply 3) ≠ 𝟙 (quotientFunctor.obj P) :=
  ⟨source_class_ne_identity 2 (by decide), source_class_ne_identity 3 (by decide)⟩

/-- The exported simultaneous-map law is consumed for the two nonidentity quotient classes. -/
example : tensorClassMap 2 3 = quotientFunctor.map (mapAt ℤ (multiply 2) (multiply 3)) :=
  tensorClassMap_eq 2 3

/-- The identified degree-zero homology generator is nonzero and has coordinate one. -/
example : tensorHomologyIso.hom.hom generator = 1 ∧ generator ≠ 0 :=
  ⟨generator_coordinate, generator_ne_zero⟩

/-- The actual uncurried quotient-class map sends the homology generator to six. -/
example : readout 2 3 = 6 := by simpa using readout_mul 2 3

/-- The separate single-factor and zero controls retain distinct values. -/
example : readout 2 1 = 2 ∧ readout 1 3 = 3 ∧ readout 0 1 = 0 := by
  exact ⟨by simpa using readout_mul 2 1,
    by simpa using readout_mul 1 3, by simpa using readout_mul 0 1⟩

/-- The paired homology value distinguishes six from either single-factor map or the zero map. -/
example : readout 2 3 ≠ readout 2 1 ∧ readout 2 3 ≠ readout 1 3 ∧ readout 2 3 ≠ 0 := by
  norm_num [readout_mul]

end HomotopyTensorFunctorIntegerTests
