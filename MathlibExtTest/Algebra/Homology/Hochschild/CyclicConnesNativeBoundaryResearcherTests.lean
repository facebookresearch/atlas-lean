/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBIAlgebraNaturality
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesSBINativeTriangle
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientWindowComparison
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesResearcherFunctor
import MathlibExt.Algebra.Category.ModuleCat.CycleClass
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# A nonflat polynomial native SBI boundary

For A=(ℤ/2)[T] over ℤ, the column-two polynomial word gives a genuine
alternating-tail cycle. Its native short-exact boundary is the retained
column-one prefix class, which maps to a nonzero Connes derivative class.
Both the algebra and coefficient fixtures use actual nonidentity maps.
The coefficient window and homotopy-category comparisons have no flatness
or model-output isomorphism premise.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.NativeBoundaryResearcherTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev K := NonUnital.cyclicBicomplex ℤ A
private abbrev L := CyclicConnes.regularMixed ℤ A
private abbrev S := alternatingSequence ℤ A
private abbrev T := regularSequence ℤ A
private abbrev P := S.X₁
private abbrev C := S.X₂
private abbrev Q := S.X₃
private abbrev H := L.underlying
private abbrev hS := alternatingSequence_shortExact ℤ A

private def word0 (a : A) : NonUnital.chainLevel ℤ A A 0 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def word1 (a b : A) : NonUnital.chainLevel ℤ A A 1 :=
  a ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => b)

private def fullWord : C.X 2 :=
  (CyclicConnes.cyclicι ℤ A 2 0 2 rfl).hom (word0 Polynomial.X)
private def prefixWord : P.X 1 :=
  (K.partialTotalComponent 1 (1 : Fin 2) 0 1 rfl).hom (word0 Polynomial.X)
private def tailWord : Q.X 2 := (S.g.f 2).hom fullWord

example : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : A => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : A) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

private theorem norm_zero (x : NonUnital.chainLevel ℤ A A 0) :
    (CyclicConnes.N ℤ A 0).hom x = x := by
  change TensorPower.consNorm ℤ A 0 x = x
  rw [TensorPower.consNorm_zero]
  rfl

private theorem prefixWord_inclusion :
    (S.f.f 1).hom prefixWord =
      (CyclicConnes.cyclicι ℤ A 1 0 1 rfl).hom (word0 Polynomial.X) := by
  exact ConcreteCategory.congr_hom
    (K.partialTotalComponent_comp_partialTotalι 1 (1 : Fin 2) 0 1 rfl)
    (word0 Polynomial.X)

private theorem fullWord_boundary : (C.d 2 1).hom fullWord = (S.f.f 1).hom prefixWord := by
  have h := ConcreteCategory.congr_hom
    (CyclicConnes.cyclicι_d_zero_degree ℤ A 1 2 1 rfl rfl) (word0 Polynomial.X)
  rw [prefixWord_inclusion]
  simp only [if_neg (by decide : ¬ Even (1 : ℕ))] at h
  exact h.trans (congrArg (CyclicConnes.cyclicι ℤ A 1 0 1 rfl).hom (norm_zero _))

private theorem tailWord_cycle : (Q.d 2 1).hom tailWord = 0 := by
  have hg := ConcreteCategory.congr_hom (S.g.comm 2 1) fullWord
  change (Q.d 2 1).hom tailWord = (S.g.f 1).hom ((C.d 2 1).hom fullWord) at hg
  rw [hg, fullWord_boundary]
  have hz := ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) S.zero) prefixWord
  exact hz

private theorem prefixWord_cycle : (P.d 1 0).hom prefixWord = 0 := by
  apply (ModuleCat.mono_iff_injective (S.f.f 0)).mp inferInstance
  have hf := ConcreteCategory.congr_hom (S.f.comm 1 0) prefixWord
  change (S.f.f 0).hom ((P.d 1 0).hom prefixWord) =
    (C.d 1 0).hom ((S.f.f 1).hom prefixWord) at hf
  rw [hf, prefixWord_inclusion]
  have h := ConcreteCategory.congr_hom
    (CyclicConnes.cyclicι_d_zero_degree ℤ A 0 1 0 rfl rfl) (word0 Polynomial.X)
  simp only [even_zero, if_true] at h
  have ha : (CyclicConnes.a ℤ A 0).hom (word0 Polynomial.X) = 0 := by
    change word0 Polynomial.X -
      TensorPower.consCyclicOperator ℤ A 0 (word0 Polynomial.X) = 0
    rw [TensorPower.consCyclicOperator_zero, sub_self]
  rw [h, ha, map_zero]
  exact (S.f.f 0).hom.map_zero.symm

private def prefixClass : P.homology 1 :=
  ModuleCat.cycleClassAt P 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    prefixWord prefixWord_cycle

private def tailClass : Q.homology 2 :=
  ModuleCat.cycleClassAt Q 3 2 1
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    tailWord tailWord_cycle

private def point {X : ModuleCat ℤ} (x : X) : ModuleCat.of ℤ ℤ ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ X x)

private theorem point_comp {X Y : ModuleCat ℤ} (f : X ⟶ Y) (x : X) :
    point x ≫ f = point (f.hom x) := by
  apply ModuleCat.hom_ext
  exact LinearMap.comp_toSpanSingleton f.hom x

private theorem lifted_class_point
    (B : ChainComplex (ModuleCat ℤ) ℕ) (i j : ℕ)
    (hj : (ComplexShape.down ℕ).next i = j)
    (x : B.X i) (hx : (B.d i j).hom x = 0) :
    (B.liftCycles (point x) j hj (by
      rw [point_comp, hx]
      simp only [point, LinearMap.toSpanSingleton_zero, ModuleCat.ofHom_zero]) ≫
        B.homologyπ i).hom (1 : ℤ) =
      ModuleCat.cycleClassAt B ((ComplexShape.down ℕ).prev i) i j rfl hj x hx := by
  subst j
  simp only [ModuleCat.cycleClassAt, HomologicalComplex.homologyIsoSc'_eq_refl,
    Iso.refl_inv, ModuleCat.hom_id, LinearMap.id_apply,
    ShortComplex.moduleCycleClass_eq_homologyπ]
  have hz : (B.liftCycles (point x) _ rfl _).hom 1 =
      (B.sc i).moduleCatCyclesIso.inv.hom ⟨x, hx⟩ := by
    apply (ModuleCat.mono_iff_injective (B.iCycles i)).mp inferInstance
    have hl := ConcreteCategory.congr_hom (B.liftCycles_i (point x) _ rfl _) (1 : ℤ)
    have hr := ConcreteCategory.congr_hom (B.sc i).moduleCatCyclesIso_inv_iCycles ⟨x, hx⟩
    simpa only [point, LinearMap.toSpanSingleton_apply_one] using hl.trans hr.symm
  exact congrArg (B.homologyπ i).hom hz

private theorem native_boundary_value : (hS.δ 2 1 rfl).hom tailClass = prefixClass := by
  have hx3 : point tailWord ≫ Q.d 2 1 = 0 := by
    rw [point_comp, tailWord_cycle]
    simp only [point, LinearMap.toSpanSingleton_zero, ModuleCat.ofHom_zero]
  have hx2 : point fullWord ≫ S.g.f 2 = point tailWord := point_comp _ _
  have hx1 : point prefixWord ≫ S.f.f 1 = point fullWord ≫ C.d 2 1 := by
    rw [point_comp, point_comp, fullWord_boundary]
  have h := ConcreteCategory.congr_hom
    (hS.δ_eq 2 1 rfl (point tailWord) hx3 (point fullWord) hx2
      (point prefixWord) hx1 0
      ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)))
      (1 : ℤ)
  rw [lifted_class_point, lifted_class_point] at h
  rw [(ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel 3 2 from rfl),
    (ComplexShape.down ℕ).prev_eq'
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl)] at h
  exact h

example : (hS.δ 2 1 rfl).hom tailClass = prefixClass := native_boundary_value

private def ordinaryMap : P ⟶ H :=
  prefixProjection ℤ A ≫ L.connesFirstColumnIso.hom
private def connesWord : H.X 1 := (L.B 0).hom (word0 Polynomial.X)

private theorem ordinaryMap_prefixWord : (ordinaryMap.f 1).hom prefixWord = connesWord := by
  apply (ModuleCat.mono_iff_injective (L.connesOrdinaryInclusion.f 1)).mp inferInstance
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 1) (prefixProjection_ι ℤ A)) prefixWord
  have hc0 : ordinaryMap ≫ L.connesOrdinaryInclusion =
      prefixProjection ℤ A ≫ (regularSequence ℤ A).f := by
    dsimp only [ordinaryMap, MixedComplex.connesOrdinaryInclusion,
      MixedComplex.connesFirstColumnMap]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have he := ConcreteCategory.congr_hom (congrArg (fun f => f.f 1) hc0) prefixWord
  rw [he]
  rw [prefixWord_inclusion] at hp
  have hc := ConcreteCategory.congr_hom
    (CyclicConnes.cyclicι_projection ℤ A 1 0 1 rfl) (word0 Polynomial.X)
  rw [CyclicConnes.projectionCell_odd] at hc
  have hn := norm_zero (word0 Polynomial.X)
  rw [hp, hc]
  change (CyclicConnes.connesι ℤ A 0 1 1 rfl).hom
    ((CyclicConnes.a ℤ A 1).hom ((CyclicConnes.s ℤ A 0).hom (word0 Polynomial.X))) =
    (L.connesOrdinaryInclusion.f 1).hom connesWord
  change _ = (CyclicConnes.connesι ℤ A 0 1 1 rfl).hom
    ((CyclicConnes.a ℤ A 1).hom ((CyclicConnes.s ℤ A 0).hom
      ((CyclicConnes.N ℤ A 0).hom (word0 Polynomial.X))))
  rw [hn]

private def δ : Derivation ℤ A A where
  toLinearMap := (Polynomial.derivative : A →ₗ[F] A).restrictScalars ℤ
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' a b := by
    change Polynomial.derivative (a * b) =
      a * Polynomial.derivative b + b * Polynomial.derivative a
    rw [Polynomial.derivative_mul, mul_comm (Polynomial.derivative a) b, add_comm]

private theorem connesWord_reader : Symmetric.degreeOneDerivation ℤ A A δ connesWord = 1 := by
  rw [connesWord, word0, CyclicConnes.regularMixed, MixedComplex.ofBoundaryHomotopy_B,
    NonUnital.connesBoundaryHomotopy_hom, NonUnital.connesBoundary_zero_tprod]
  rw [map_add, Symmetric.degreeOneDerivation_tprod, Symmetric.degreeOneDerivation_tprod]
  simp only [δ, Polynomial.derivative_X, Polynomial.derivative_one,
    one_smul, zero_smul, add_zero]

private theorem connesWord_cycle : (H.d 1 0).hom connesWord = 0 := by
  have h := (GroundCyclic.regularHochschildIso ℤ A).hom.comm 1 0
  simp only [GroundCyclic.regularHochschildIso_hom_f, Category.id_comp,
    Category.comp_id, Symmetric.boundary_one_zero] at h
  rw [← h, ModuleCat.hom_zero, LinearMap.zero_apply]

private def connesClass : H.homology 1 :=
  ModuleCat.cycleClassAt H 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    connesWord connesWord_cycle

private theorem connesClass_ne_zero : connesClass ≠ 0 := by
  intro h
  have hb := (ModuleCat.cycleClassAt_eq_zero_iff H 2 1 0 _ _ connesWord connesWord_cycle).mp h
  have hd := (GroundCyclic.regularHochschildIso ℤ A).hom.comm 2 1
  simp only [GroundCyclic.regularHochschildIso_hom_f,
    Category.id_comp, Category.comp_id] at hd
  rw [← hd] at hb
  change connesWord ∈ LinearMap.range (Symmetric.algebraBoundary ℤ A A 1) at hb
  exact Symmetric.degreeOneDerivation_not_boundary ℤ A A δ connesWord
    (by rw [connesWord_reader]; exact one_ne_zero) hb

private theorem prefixClass_ne_zero : prefixClass ≠ 0 := by
  intro h
  have hn := ModuleCat.cycleClassAt_naturality P ordinaryMap 2 1 0 _ _
    prefixWord prefixWord_cycle (by rw [ordinaryMap_prefixWord]; exact connesWord_cycle)
  rw [h, map_zero, ordinaryMap_prefixWord] at hn
  exact connesClass_ne_zero hn.symm

example : prefixClass ≠ 0 := prefixClass_ne_zero

example : tailClass ≠ 0 := by
  intro h
  have e := native_boundary_value
  rw [h, map_zero] at e
  exact prefixClass_ne_zero e.symm

example : (hS.δ 2 1 rfl).hom tailClass ≠ 0 := by
  rw [native_boundary_value]
  exact prefixClass_ne_zero

example : hS.δ 2 1 rfl ≠ 0 := by
  intro h
  have e := native_boundary_value
  rw [h, ModuleCat.hom_zero, LinearMap.zero_apply] at e
  exact prefixClass_ne_zero e.symm

example : hS.δ 2 1 rfl ≫ HomologicalComplex.homologyMap (prefixProjection ℤ A) 1 =
    HomologicalComplex.homologyMap (tailComparison ℤ A) 2 ≫
      (regularSequence_shortExact ℤ A).δ 2 1 rfl :=
  nativeBoundary_naturality ℤ A 2 1 rfl

example : IsIso (prefixHomotopyCategoryIso ℤ A).hom := by infer_instance

private def square : A →ₐ[ℤ] A := (Polynomial.aeval ((Polynomial.X : A) ^ 2)).restrictScalars ℤ
private def translate : A →ₐ[ℤ] A := (Polynomial.aeval ((Polynomial.X : A) + 1)).restrictScalars ℤ
private def coefficientMap : ModuleCat.of ℤ A ⟶ ModuleCat.of ℤ A :=
  ModuleCat.ofHom translate.toLinearMap

example : square ≠ AlgHom.id ℤ A := by
  intro h
  have he := congrArg (fun f : A →ₐ[ℤ] A => (f Polynomial.X).coeff 1) h
  norm_num [square] at he

example : coefficientMap ≠ 𝟙 (ModuleCat.of ℤ A) := by
  intro h
  have he := congrArg (fun f : ModuleCat.of ℤ A ⟶ ModuleCat.of ℤ A =>
    (f.hom Polynomial.X).coeff 0) h
  norm_num [coefficientMap, translate] at he

example : IsIso (coefficientWindowIso ℤ A (ModuleCat.of ℤ A) 0).hom := by infer_instance

example : (alternatingCoefficientSequence_shortExact ℤ A (ModuleCat.of ℤ A)).δ 2 1 rfl ≫
      HomologicalComplex.homologyMap
        ((coefficientSequenceComparison ℤ A).app (ModuleCat.of ℤ A)).τ₁ 1 =
    HomologicalComplex.homologyMap
        ((coefficientSequenceComparison ℤ A).app (ModuleCat.of ℤ A)).τ₃ 2 ≫
      (regularCoefficientSequence_shortExact ℤ A (ModuleCat.of ℤ A)).δ 2 1 rfl :=
  coefficientNativeBoundary_comparison ℤ A (ModuleCat.of ℤ A) 2 1 rfl

example :
    ResolvedCoefficientTensor.homotopyBaseChange ℤ
        (CyclicCoefficients.algebraMap ℤ square) coefficientMap ≫
      (CyclicConnes.Researcher.coefficientFunctorComparison ℤ A).hom.app (ModuleCat.of ℤ A) =
    (CyclicConnes.Researcher.coefficientFunctorComparison ℤ A).hom.app (ModuleCat.of ℤ A) ≫
      ResolvedCoefficientTensor.homotopyBaseChange ℤ
        (CyclicConnes.liftedRegularTotalMap ℤ A square) coefficientMap :=
  CyclicConnes.Researcher.coefficientFunctorComparison_baseChange ℤ A square coefficientMap

example : actualAlternatingBoundary ℤ A 0 ≫ actualAlternatingInclusion ℤ A 1 = 0 :=
  actualAlternatingBoundary_inclusion ℤ A 0

example : (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (alternatingCochainSequence ℤ A).f)
        (-2) (-1) (by norm_num) =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-2)).hom.app _ ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex (alternatingCochainSequence ℤ A)) (-2) ≫
      (alternatingCochainSequence_shortExact ℤ A).δ (-2) (-1) (by norm_num) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-1)).inv.app _ :=
  alternatingNativeTriangleBoundary ℤ A 2 1 rfl

end ModuleCat.Algebra.Hochschild.NativeBoundaryResearcherTests
