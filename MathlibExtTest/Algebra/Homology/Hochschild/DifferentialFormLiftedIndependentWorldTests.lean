/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality.Lifted
import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality.Functoriality
import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Independent-world form and homology maps over ZMod 6

The polynomial source lives in Type 0, its lifted target algebra in Type 1, and its target
coefficient module in Type 2. Multiplication by two gives a nonzero X-form image, detected
by the inverse algebra lift and the polynomial derivative.

A separate constant zero-differential integer-indexed cochain model tests the general
original-carrier homology map from Type 0 to Type 2. Composing the actual coefficient-down
map with multiplication by two recovers a native doubling chain map; its class-of-one
coordinate is two, so the forward homology map is nonzero.
-/

noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct

namespace DifferentialFormLiftedIndependentWorldTests

private abbrev k := ZMod 6
private abbrev A := Polynomial k
private abbrev B := ULift.{1} A
private abbrev N := ULift.{2} A

private instance : Module B N :=
  Module.compHom N (ULift.ringEquiv : B ≃+* A).toRingHom

private instance : SMulCommClass k B N where
  smul_comm r b n := by
    apply ULift.ext
    change r • (b.down * n.down) = b.down * (r • n.down)
    simp only [Algebra.smul_def]
    ring

private instance : IsScalarTower k B N where
  smul_assoc r b n := by
    apply ULift.ext
    change (r • b.down) * n.down = r • (b.down * n.down)
    simp only [Algebra.smul_def, mul_assoc]

private def g : A →ₐ[k] B := (ULift.algEquiv : B ≃ₐ[k] A).symm.toAlgHom
private def backAlgebra : B →ₐ[k] A := (ULift.algEquiv : B ≃ₐ[k] A).toAlgHom

private def f : A →ₗ[k] N where
  toFun a := ULift.up ((2 : A) * a)
  map_add' a b := by simp only [mul_add]; rfl
  map_smul' r a := by
    apply ULift.ext
    change (2 : A) * (r • a) = r • ((2 : A) * a)
    simp only [Algebra.smul_def]
    ring

private def back : N →ₗ[k] A := (ULift.moduleEquiv : N ≃ₗ[k] A).toLinearMap

private lemma compatible (a m : A) : f (a • m) = g a • f m := by
  apply ULift.ext
  change (2 : A) * (a * m) = a * ((2 : A) * m)
  ring

private lemma backCompatible (b : B) (n : N) :
    back (b • n) = backAlgebra b • back n := rfl

private lemma back_g (a : A) : backAlgebra (g a) = a :=
  (ULift.algEquiv : B ≃ₐ[k] A).apply_symm_apply a

private lemma back_f_one : back (f (1 : A)) = (2 : A) := mul_one _

open ModuleCat.Algebra.Hochschild.Symmetric

private def baseRead : A ⊗[A] (⋀[A]^1 (KaehlerDifferential k A)) →ₗ[A] A :=
  (Polynomial.mkDerivation k (1 : A)).liftKaehlerDifferential.comp
    ((exteriorPower.oneEquiv A (KaehlerDifferential k A)).toLinearMap.comp
      (TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential k A))).toLinearMap)

private lemma baseRead_word (m a : A) :
    baseRead (m ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D k A a)) =
    m * Polynomial.mkDerivation k (1 : A) a := by
  change (Polynomial.mkDerivation k (1 : A)).liftKaehlerDifferential
    ((exteriorPower.oneEquiv A (KaehlerDifferential k A)).toLinearMap
      ((TensorProduct.lid A (⋀[A]^1 (KaehlerDifferential k A))).toLinearMap
        (m ⊗ₜ[A] exteriorPower.ιMulti A 1
          (fun _ : Fin 1 => KaehlerDifferential.D k A a)))) = _
  simp only [LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, map_smul,
    exteriorPower.oneEquiv_ιMulti, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul]

private def read : N ⊗[B] (⋀[B]^1 (KaehlerDifferential k B)) →ₗ[k] A :=
  (baseRead.restrictScalars k).comp
    (coefficientFormAlgebraLinearMap backAlgebra back backCompatible 1)

private abbrev word : A ⊗[k] TensorPower k 1 A :=
  (1 : A) ⊗ₜ[k] PiTensorProduct.tprod k (fun _ : Fin 1 => (Polynomial.X : A))

private abbrev liftedSource :=
  ModuleCat.LiftedComplexMaps.complexAt.{2} (chainComplex k A A)

private abbrev liftedTargetForm :=
  ModuleCat.LiftedComplexMaps.complexAt.{2} (coefficientDifferentialFormComplex k B N)

private abbrev FA := ModuleCat.uliftFunctor.{2, 0} k
private abbrev FB := ModuleCat.uliftFunctor.{2, 2} k

private def liftedImage : liftedTargetForm.X 1 :=
  (((FB.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (coefficientDifferentialFormChainMap k B N)).f 1).hom
      (((liftedOriginalAlgebraCoefficientMapAt.{0} g f compatible).f 1).hom (ULift.up word))

private def liftedFormImage : liftedTargetForm.X 1 :=
  ((liftedCoefficientFormAlgebraMapAt.{0} g f compatible).f 1).hom
    ((((FA.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (coefficientDifferentialFormChainMap k A A)).f 1).hom (ULift.up word))

private lemma lifted_square : liftedImage = liftedFormImage :=
  congrArg
    (fun φ : liftedSource ⟶ liftedTargetForm => (φ.f 1).hom (ULift.up word))
    (coefficientDifferentialFormChainMap_algebra_lifted.{0} g f compatible)

private lemma lifted_read : read liftedImage.down.down = (2 : A) := by
  change read (coefficientFormProjection k B N 1
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f 1 word)) = _
  have hs := LinearMap.congr_fun (coefficientFormProjection_algebra g f compatible 1) word
  rw [← hs]
  change baseRead
    (coefficientFormAlgebraLinearMap backAlgebra back backCompatible 1
      (coefficientFormAlgebraLinearMap g f compatible 1
        (coefficientFormProjection k A A 1 word))) = _
  rw [word, coefficientFormProjection_tprod,
    coefficientFormAlgebraLinearMap_differentialWord,
    coefficientFormAlgebraLinearMap_differentialWord, back_g, back_f_one,
    baseRead_word, Polynomial.mkDerivation_X, mul_one]

example : ((liftedOriginalAlgebraCoefficientMapAt.{0} g f compatible).f 1).hom
    (ULift.up word) =
      ULift.up (f (1 : A) ⊗ₜ[k] PiTensorProduct.tprod k
        (fun _ : Fin 1 => g (Polynomial.X : A))) :=
  liftedOriginalAlgebraCoefficientMapAt_tprod.{0} g f compatible 1 1 _

example : ((liftedCoefficientFormAlgebraMapAt.{0} g f compatible).f 1).hom
    (ULift.up (ULift.up ((1 : A) ⊗ₜ[A] exteriorPower.ιMulti A 1
      (fun _ : Fin 1 => KaehlerDifferential.D k A (Polynomial.X : A))))) =
      ULift.up (ULift.up (f (1 : A) ⊗ₜ[B] exteriorPower.ιMulti B 1
        (fun _ : Fin 1 => KaehlerDifferential.D k B (g (Polynomial.X : A))))) :=
  liftedCoefficientFormAlgebraMapAt_word.{0} g f compatible 1 1 _

example : liftedImage = liftedFormImage ∧
    read liftedImage.down.down = (2 : A) ∧ liftedImage ≠ 0 := by
  refine ⟨lifted_square, lifted_read, ?_⟩
  intro hz
  have hb := congrArg (fun v : liftedTargetForm.X 1 => read v.down.down) hz
  have hzero : (2 : A) = 0 := lifted_read.symm.trans (hb.trans (map_zero read))
  have hc := congrArg (fun a : A => a.coeff 0) hzero
  norm_num at hc

private abbrev c := ComplexShape.up ℤ
private abbrev K0 : CochainComplex (ModuleCat.{0} k) ℤ :=
  (zeroDifferentialFunctor (C := ModuleCat.{0} k) c).obj
    (fun _ => ModuleCat.of k A)
private abbrev L0 : CochainComplex (ModuleCat.{2} k) ℤ :=
  (zeroDifferentialFunctor (C := ModuleCat.{2} k) c).obj
    (fun _ => ModuleCat.of k N)

private lemma K0_zero (i j : ℤ) : K0.d i j = 0 := rfl

private def degreeForward (i : ℤ) : K0.X i →ₗ[k] L0.X i := f
private def degreeBack (i : ℤ) : L0.X i →ₗ[k] K0.X i := back

private lemma forward_comm : ∀ i j, c.Rel i j →
    (L0.d i j).hom.comp (degreeForward i) =
      (degreeForward j).comp (K0.d i j).hom := by
  intro i j hij
  change (0 : N →ₗ[k] N).comp f = f.comp (0 : A →ₗ[k] A)
  simp only [LinearMap.zero_comp, LinearMap.comp_zero]

private lemma back_comm : ∀ i j, c.Rel i j →
    (K0.d i j).hom.comp (degreeBack i) =
      (degreeBack j).comp (L0.d i j).hom := by
  intro i j hij
  change (0 : A →ₗ[k] A).comp back = back.comp (0 : N →ₗ[k] N)
  simp only [LinearMap.zero_comp, LinearMap.comp_zero]

private def twice : K0 ⟶ K0 :=
  (zeroDifferentialFunctor (C := ModuleCat.{0} k) c).map
    (fun _ => ModuleCat.ofHom (back.comp f))

private lemma raw_comp (i : ℤ) :
    (ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{0} degreeBack back_comm i).comp
        (ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{0} degreeForward forward_comm i) =
      (HomologicalComplex.homologyMap twice i).hom := by
  have hc := ModuleCat.LiftedComplexMaps.rawHomologyMapAt_comp.{0}
    degreeForward degreeBack forward_comm back_comm i
  calc
    _ = ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{2}
        (fun j => (degreeBack j).comp (degreeForward j))
        (by
          intro a b hab
          change (0 : A →ₗ[k] A).comp (back.comp f) =
            (back.comp f).comp (0 : A →ₗ[k] A)
          simp only [LinearMap.zero_comp, LinearMap.comp_zero]) i := hc
    _ = ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{2} (fun j => (twice.f j).hom)
        (fun a b _ => congrArg ModuleCat.Hom.hom (twice.comm a b)) i :=
      ModuleCat.LiftedComplexMaps.rawHomologyMapAt_congr _ _ _ _ (by intro j; rfl) i
    _ = _ := ModuleCat.LiftedComplexMaps.rawHomologyMapAt_ofHom.{2} twice i

private def classAt (i : ℤ) : K0.homology i :=
  (HomologicalComplex.zeroDifferentialClassMap K0 i K0_zero).hom (1 : A)

private def readH (i : ℤ) : K0.homology i →ₗ[k] A :=
  (HomologicalComplex.zeroDifferentialHomologyIso K0 i K0_zero).hom.hom

private lemma read_class (i : ℤ) : readH i (classAt i) = (1 : A) :=
  congrArg (fun q : K0.X i ⟶ K0.X i => q.hom (1 : A))
    (HomologicalComplex.zeroDifferentialClassMap_homologyIso K0 i K0_zero)

private def forwardClass (i : ℤ) : L0.homology i :=
  ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{0} degreeForward forward_comm i (classAt i)

private def homologyRead (i : ℤ) : L0.homology i →ₗ[k] A :=
  (readH i).comp (ModuleCat.LiftedComplexMaps.rawHomologyMapAt.{0} degreeBack back_comm i)

private lemma homology_read (i : ℤ) : homologyRead i (forwardClass i) = (2 : A) := by
  have hn := HomologicalComplex.zeroDifferentialHomologyIso_naturality
    twice i K0_zero K0_zero
  have hv : readH i ((HomologicalComplex.homologyMap twice i).hom (classAt i)) =
      (twice.f i).hom (readH i (classAt i)) :=
    congrArg (fun q : K0.homology i ⟶ K0.X i => q.hom (classAt i)) hn
  calc
    _ = readH i ((HomologicalComplex.homologyMap twice i).hom (classAt i)) :=
      congrArg (readH i) (LinearMap.congr_fun (raw_comp i) (classAt i))
    _ = (twice.f i).hom (readH i (classAt i)) := hv
    _ = (2 : A) := by
      rw [read_class]
      exact back_f_one

example (i : ℤ) : homologyRead i (forwardClass i) = (2 : A) ∧ forwardClass i ≠ 0 := by
  refine ⟨homology_read i, ?_⟩
  intro hz
  have hb := congrArg (homologyRead i) hz
  have hzero : (2 : A) = 0 := (homology_read i).symm.trans
    (hb.trans (map_zero (homologyRead i)))
  have hc := congrArg (fun a : A => a.coeff 0) hzero
  norm_num at hc

example : homologyRead (-1) (forwardClass (-1)) = (2 : A) :=
  homology_read (-1)

example (n : ℕ) : Function.Surjective (coefficientFormProjection k A A n) :=
  coefficientFormProjection_surjective k A A n

example :
    coefficientFormAlgebraLinearMap (AlgHom.id k A) (LinearMap.id : A →ₗ[k] A)
        (fun _ _ => rfl) 1 (coefficientFormProjection k A A 1 word) =
      coefficientFormProjection k A A 1 word :=
  LinearMap.congr_fun (coefficientFormAlgebraLinearMap_id (k := k) (A := A) (M := A) 1)
    (coefficientFormProjection k A A 1 word)

example :
    coefficientFormAlgebraLinearMap backAlgebra back backCompatible 1
        (coefficientFormAlgebraLinearMap g f compatible 1
          (coefficientFormProjection k A A 1 word)) =
      coefficientFormAlgebraLinearMap (backAlgebra.comp g) (back.comp f)
        (fun a m => (congrArg back (compatible a m)).trans
          (backCompatible (g a) (f m))) 1 (coefficientFormProjection k A A 1 word) :=
  LinearMap.congr_fun
    (coefficientFormAlgebraLinearMap_comp g backAlgebra f back compatible backCompatible 1)
    (coefficientFormProjection k A A 1 word)

example :
    baseRead (coefficientFormAlgebraLinearMap backAlgebra back backCompatible 1
      (coefficientFormAlgebraLinearMap g f compatible 1
        (coefficientFormProjection k A A 1 word))) = (2 : A) ∧
    coefficientFormAlgebraLinearMap (backAlgebra.comp g) (back.comp f)
      (fun a m => (congrArg back (compatible a m)).trans
        (backCompatible (g a) (f m))) 1 (coefficientFormProjection k A A 1 word) ≠ 0 := by
  have hcomp := LinearMap.congr_fun
    (coefficientFormAlgebraLinearMap_comp g backAlgebra f back compatible backCompatible 1)
    (coefficientFormProjection k A A 1 word)
  have hread : baseRead
      (coefficientFormAlgebraLinearMap backAlgebra back backCompatible 1
        (coefficientFormAlgebraLinearMap g f compatible 1
          (coefficientFormProjection k A A 1 word))) = (2 : A) := by
    rw [word, coefficientFormProjection_tprod,
      coefficientFormAlgebraLinearMap_differentialWord,
      coefficientFormAlgebraLinearMap_differentialWord, back_g, back_f_one,
      baseRead_word, Polynomial.mkDerivation_X, mul_one]
  refine ⟨hread, ?_⟩
  intro hz
  have hv : baseRead
      (coefficientFormAlgebraLinearMap (backAlgebra.comp g) (back.comp f)
        (fun a m => (congrArg back (compatible a m)).trans
          (backCompatible (g a) (f m))) 1 (coefficientFormProjection k A A 1 word)) =
      (2 : A) := (congrArg baseRead hcomp).symm.trans hread
  have hzero := congrArg baseRead hz
  have bad : (2 : A) = 0 := hv.symm.trans (hzero.trans (map_zero baseRead))
  have hc := congrArg (fun a : A => a.coeff 0) bad
  norm_num at hc

end DifferentialFormLiftedIndependentWorldTests
