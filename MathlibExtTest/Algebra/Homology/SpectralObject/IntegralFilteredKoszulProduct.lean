/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A genuinely nonflat integral filtered Koszul product

The ground ring is ℤ. The coefficient ℤ-module is ℤ/6, and its two-term DGA has a unit in
degree zero, an exterior generator ε in degree minus one, and dε = 2. Multiplication comes
from the actual ℤ-bilinear multiplication on ℤ/6; the degree-zero object is not identified
with the integral tensor unit. Both odd Leibniz terms are nonzero 2ε, their signed difference
vanishes, and their incorrect sum is nonzero 4ε.

The filtration has zero negative cuts, the degree-zero subcomplex at cut zero, and the whole
DGA at positive cuts. Actual monomorphic inclusions and multiplicative closure construct the
interval pairing; no pairing or connecting-map equation is an input hypothesis.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory
open scoped ZeroObject TensorProduct

namespace MathlibExtTest.IntegralFilteredKoszulProduct

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ R
private abbrev c := ComplexShape.up ℤ
private abbrev doubleA : A ⟶ A := 𝟙 A + 𝟙 A

private lemma coefficient_not_flat : ¬ Module.Flat ℤ R := by
  intro h
  letI := h
  have hr : IsRegular (6 : ℤ) := IsRegular.of_ne_zero (by decide : (6 : ℤ) ≠ 0)
  have hz : (6 : ℤ) • (1 : R) = (6 : ℤ) • (0 : R) := by decide
  have hh := (Module.Flat.isSMulRegular_of_isRegular (M := R) hr) hz
  exact (by decide : (1 : R) ≠ 0) hh

private abbrev K : CochainComplex C ℤ where
  X i := if i = -1 ∨ i = 0 then A else 0
  d i j := if h : i = -1 ∧ j = 0 then
    eqToHom (by simp [h.1]) ≫ doubleA ≫ eqToHom (by simp [h.2]) else 0
  shape i j hij := by
    by_cases hd : i = -1 ∧ j = 0
    · exact False.elim (hij (by change i + 1 = j; omega))
    · exact dif_neg hd
  d_comp_d' i j k hij hjk := by
    by_cases hd : i = -1 ∧ j = 0
    · have hd' : ¬ (j = -1 ∧ k = 0) := by omega
      simp only [dif_neg hd', comp_zero]
    · simp only [dif_neg hd, zero_comp]

private abbrev F₀ : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj A
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero
private abbrev ε : K.X (-1) := (1 : R)
private abbrev unit : K.X 0 := (1 : R)

private def inclusion : F₀ ⟶ K := HomologicalComplex.mkHomFromSingle
  (eqToHom (by simp [K])) (by
    intro j hj
    have h0 : K.d 0 j = 0 := by simp [K]
    rw [h0]
    exact comp_zero)

private instance inclusion_mono : Mono inclusion := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = 0
  · subst i
    dsimp only [inclusion]
    rw [HomologicalComplex.mkHomFromSingle_f]
    infer_instance
  · have hz : IsZero (F₀.X i) := HomologicalComplex.isZero_single_obj_X c 0 A i hi
    exact ⟨fun f g _ => hz.eq_of_tgt _ _⟩

private instance zero_mono : Mono (0 : O ⟶ F₀) :=
  ⟨fun f g _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩
private abbrev diagram : Fin 3 ⥤ CochainComplex C ℤ := mk₂ (0 : O ⟶ F₀) inclusion

private lemma diagram_mono {i j : Fin 3} (f : i ⟶ j) : Mono (diagram.map f) := by
  fin_cases i <;> fin_cases j
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_zero : IsZero O).eq_of_tgt _ _⟩
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_zero : IsZero O).eq_of_tgt _ _⟩
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_zero : IsZero O).eq_of_tgt _ _⟩
  · exact False.elim (by have h := leOfHom f; omega)
  · have hf : f = 𝟙 (1 : Fin 3) := Subsingleton.elim _ _
    rw [hf, diagram.map_id]
    infer_instance
  · change Mono inclusion
    infer_instance
  · exact False.elim (by have h := leOfHom f; omega)
  · exact False.elim (by have h := leOfHom f; omega)
  · have hf : f = 𝟙 (2 : Fin 3) := Subsingleton.elim _ _
    rw [hf, diagram.map_id]
    infer_instance

private def stage (a : EInt) : Fin 3 :=
  if a < (0 : EInt) then 0 else if a = 0 then 1 else 2

private lemma stage_monotone : Monotone stage := by
  intro a b hab
  by_cases ha : a < (0 : EInt)
  · rw [show stage a = 0 by simp [stage, ha]]
    exact Fin.zero_le _
  · by_cases ha0 : a = (0 : EInt)
    · subst a
      by_cases hb0 : b = (0 : EInt)
      · subst b; exact le_rfl
      · have hb : ¬ b < (0 : EInt) := not_lt.mpr hab
        simp [stage, hb, hb0]
    · have hapos : (0 : EInt) ≤ a := le_of_not_gt ha
      have hb : ¬ b < (0 : EInt) := fun h => ha (lt_of_le_of_lt hab h)
      have hb0 : b ≠ (0 : EInt) := by
        intro h
        exact ha0 (le_antisymm (h ▸ hab) hapos)
      simp [stage, ha, ha0, hb, hb0]

private def stageFunctor : EInt ⥤ Fin 3 where
  obj := stage
  map f := homOfLE (stage_monotone (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _
private abbrev F : EInt ⥤ CochainComplex C ℤ := stageFunctor ⋙ diagram
private lemma filtration_mono {a b : EInt} (f : a ⟶ b) : Mono (F.map f) :=
  diagram_mono (stageFunctor.map f)
private lemma stage_top : stage (⊤ : EInt) = 2 := by
  have hn : ¬ (⊤ : EInt) < 0 := not_lt.mpr le_top
  have he : (⊤ : EInt) ≠ 0 := (WithBotTop.coe_ne_top (0 : ℤ)).symm
  simp only [stage, if_neg hn, if_neg he]
private lemma stage_zero : stage (0 : EInt) = 1 := by simp [stage]
private lemma stage_positive (a : ℤ) (ha : 1 ≤ a) : stage (a : EInt) = 2 := by
  have hle : (0 : EInt) ≤ (a : EInt) :=
    WithBotTop.coe_le_coe.mpr (by omega : (0 : ℤ) ≤ a)
  have hn : ¬ (a : EInt) < 0 := not_lt.mpr hle
  have he : (a : EInt) ≠ 0 := by
    intro h
    have hz : a = 0 := WithBotTop.coe_injective h
    omega
  simp only [stage, if_neg hn, if_neg he]

private def productValue (i j : ℤ) (a b : R) : R :=
  if i = -1 ∧ j = -1 then 0 else a * b

private def productBilinear (i j : ℤ) : A →ₗ[ℤ] A →ₗ[ℤ] A :=
  LinearMap.mk₂ ℤ (productValue i j)
    (by intro a b z; unfold productValue; split_ifs <;> simp [add_mul])
    (by intro r a b; unfold productValue; split_ifs <;> simp [smul_mul_assoc] <;> ring)
    (by intro a b z; unfold productValue; split_ifs <;> simp [mul_add])
    (by
      intro r a b
      unfold productValue
      split_ifs
      · exact (smul_zero r).symm
      · simpa only [mul_comm] using smul_mul_assoc r b a)

private abbrev multiplication00 : A ⊗ A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (productBilinear 0 0))
private abbrev multiplication10 : A ⊗ A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (productBilinear (-1) 0))
private abbrev multiplication01 : A ⊗ A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (productBilinear 0 (-1)))

private def degreeProduct (i j k : ℤ) (hij : i + j = k) : K.X i ⊗ K.X j ⟶ K.X k := by
  by_cases hi : i = -1 ∨ i = 0
  · by_cases hj : j = -1 ∨ j = 0
    · by_cases hk : k = -1 ∨ k = 0
      · exact (eqToHom (by simp [K, hi]) ⊗ₘ eqToHom (by simp [K, hj])) ≫
          ModuleCat.ofHom (TensorProduct.lift (productBilinear i j)) ≫ eqToHom (by simp [K, hk])
      · exact 0
    · exact 0
  · exact 0

private abbrev tensorK := HomologicalComplex.tensorObj K K
private def multiplicationComponent (k : ℤ) : tensorK.X k ⟶ K.X k :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := K) (K₂ := K) (F := curriedTensor C) (c := c)
    (fun i j hij => degreeProduct i j k (by exact hij))

private lemma multiplicationComponent_summand (i j k : ℤ) (hij : i + j = k) :
    HomologicalComplex.ιTensorObj K K i j k hij ≫ multiplicationComponent k =
      degreeProduct i j k hij := HomologicalComplex.ι_mapBifunctorDesc _ i j hij

private lemma degreeProduct_leibniz (i j : ℤ) :
    degreeProduct i j (i + j) rfl ≫ K.d (i + j) (i + j + 1) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫
        degreeProduct (i + 1) j (i + j + 1) (by omega) +
      (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
        degreeProduct i (j + 1) (i + j + 1) (by omega)) := by
  by_cases hi : i = -1 ∨ i = 0
  · by_cases hj : j = -1 ∨ j = 0
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals
        first
        | exact (isZero_zero C).eq_of_tgt _ _
        | apply ModuleCat.hom_ext
          apply TensorProduct.ext'
          intro a b
          simp [degreeProduct, K, doubleA, productBilinear, productValue,
            ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
            TensorProduct.lift.tmul, neg_one_zsmul] <;> ring
    · have hz : IsZero (K.X j) := by simpa [K, hj] using (isZero_zero C)
      exact ((tensorLeft (K.X i)).map_isZero hz).eq_of_src _ _
  · have hz : IsZero (K.X i) := by simpa [K, hi] using (isZero_zero C)
    exact ((tensorRight (K.X j)).map_isZero hz).eq_of_src _ _

private lemma tensor_summand_d (i j k : ℤ) (hij : i + j = k) :
    HomologicalComplex.ιTensorObj K K i j k hij ≫ tensorK.d k (k + 1) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫
        HomologicalComplex.ιTensorObj K K (i + 1) j (k + 1) (by omega) +
      (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
        HomologicalComplex.ιTensorObj K K i (j + 1) (k + 1) (by omega)) := by
  dsimp only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorObj]
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq K K (curriedTensor C) c
    (show c.Rel i (i + 1) from rfl) j (k + 1) (by change (i + 1) + j = k + 1; omega)]
  rw [HomologicalComplex.mapBifunctor.d₂_eq K K (curriedTensor C) c
    i (show c.Rel j (j + 1) from rfl) (k + 1) (by change i + (j + 1) = k + 1; omega)]
  simp only [ComplexShape.ε₁, ComplexShape.ε₂, ComplexShape.ε_up_ℤ,
    one_smul, Units.smul_def, curriedTensor_map_app, curriedTensor_obj_map,
    tensorHom_id, id_tensorHom]

private def globalMultiplication : tensorK ⟶ K where
  f := multiplicationComponent
  comm' k l hkl := by
    obtain rfl : l = k + 1 := hkl.symm
    apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := K) (K₂ := K)
      (F := curriedTensor C) (c := c)
    intro i j hij
    have hs : i + j = k := hij
    have hL : HomologicalComplex.ιTensorObj K K i j k hs ≫
        (multiplicationComponent k ≫ K.d k (k + 1)) =
        degreeProduct i j k hs ≫ K.d k (k + 1) := by
      rw [← Category.assoc, multiplicationComponent_summand]
    have hR : HomologicalComplex.ιTensorObj K K i j k hs ≫
        (tensorK.d k (k + 1) ≫ multiplicationComponent (k + 1)) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫ degreeProduct (i + 1) j (k + 1) (by omega) +
        (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
          degreeProduct i (j + 1) (k + 1) (by omega)) := by
      rw [← Category.assoc, tensor_summand_d, Preadditive.add_comp, Preadditive.zsmul_comp]
      simp only [Category.assoc, multiplicationComponent_summand]
    subst k
    exact hL.trans ((degreeProduct_leibniz i j).trans hR.symm)

private abbrev totalIso : F.obj ⊤ ≅ K := eqToIso (by
  change diagram.obj (stage ⊤) = K
  rw [stage_top]
  rfl)
private abbrev μ : HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤) ⟶ F.obj ⊤ :=
  HomologicalComplex.tensorHom totalIso.hom totalIso.hom ≫ globalMultiplication ≫ totalIso.inv

private lemma zero_stage_vanish :
    HomologicalComplex.tensorHom inclusion inclusion ≫ globalMultiplication ≫
      cokernel.π inclusion = 0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := F₀) (K₂ := F₀)
    (F := curriedTensor C) (c := c)
  intro i j hij
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i; subst j
      obtain rfl : k = 0 := hij.symm
      let t : F₀.X 0 ⊗ F₀.X 0 ⟶ F₀.X 0 :=
        ((HomologicalComplex.singleObjXSelf c 0 A).hom ⊗ₘ
          (HomologicalComplex.singleObjXSelf c 0 A).hom) ≫ multiplication00 ≫
            (HomologicalComplex.singleObjXSelf c 0 A).inv
      have hp : (inclusion.f 0 ⊗ₘ inclusion.f 0) ≫ degreeProduct 0 0 0 rfl =
          t ≫ inclusion.f 0 := by
        simp [t, inclusion, HomologicalComplex.mkHomFromSingle_f, degreeProduct, K,
          multiplication00, Category.assoc]
      have hz := HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
      change inclusion.f 0 ≫ (cokernel.π inclusion).f 0 = 0 at hz
      let eF := HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl
      let eK := HomologicalComplex.ιTensorObj K K 0 0 0 rfl
      let q := (HomologicalComplex.tensorHom inclusion inclusion).f 0
      let p := (cokernel.π inclusion).f 0
      have hi : eF ≫ q = (inclusion.f 0 ⊗ₘ inclusion.f 0) ≫ eK := by
        simpa only [eF, eK, q, HomologicalComplex.ιTensorObj,
          HomologicalComplex.tensorHom, curriedTensor_map_app, curriedTensor_obj_map,
          tensorHom_def, Category.assoc] using
          HomologicalComplex.ι_mapBifunctorMap inclusion inclusion (curriedTensor C) c 0 0 0 rfl
      have hm : eK ≫ globalMultiplication.f 0 = degreeProduct 0 0 0 rfl :=
        multiplicationComponent_summand 0 0 0 rfl
      have hzero : eF ≫ q ≫ globalMultiplication.f 0 ≫ p = 0 := by
        calc
          _ = (eF ≫ q) ≫ (globalMultiplication.f 0 ≫ p) :=
            (Category.assoc _ _ _).symm
          _ = ((inclusion.f 0 ⊗ₘ inclusion.f 0) ≫ eK) ≫
              (globalMultiplication.f 0 ≫ p) := congrArg (fun f => f ≫ _) hi
          _ = ((inclusion.f 0 ⊗ₘ inclusion.f 0) ≫
              (eK ≫ globalMultiplication.f 0)) ≫ p := by simp only [Category.assoc]
          _ = ((inclusion.f 0 ⊗ₘ inclusion.f 0) ≫ degreeProduct 0 0 0 rfl) ≫ p :=
            congrArg (fun f => ((inclusion.f 0 ⊗ₘ inclusion.f 0) ≫ f) ≫ p) hm
          _ = (t ≫ inclusion.f 0) ≫ p := congrArg (fun f => f ≫ p) hp
          _ = t ≫ (inclusion.f 0 ≫ p) := Category.assoc _ _ _
          _ = t ≫ 0 := congrArg (fun f => t ≫ f) hz
          _ = 0 := comp_zero
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
        comp_zero, eF, q, p] using hzero
    · have hz : IsZero (F₀.X j) := HomologicalComplex.isZero_single_obj_X c 0 A j hj
      exact ((tensorLeft (F₀.X 0)).map_isZero hz).eq_of_src _ _
  · have hz : IsZero (F₀.X i) := HomologicalComplex.isZero_single_obj_X c 0 A i hi
    exact ((tensorRight (F₀.X j)).map_isZero hz).eq_of_src _ _

private lemma filtration_multiplication :
    CategoryTheory.Abelian.SpectralObject.MultiplicationPreservesFiltration F F F μ := by
  intro a b
  by_cases ha : a < 0
  · have hz : IsZero (F.obj (a : EInt)) := by
      simpa [F, stage, ha] using (HomologicalComplex.isZero_zero : IsZero O)
    have ht : IsZero (HomologicalComplex.tensorObj (F.obj (a : EInt)) (F.obj (b : EInt))) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex.hom_ext
      intro k
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i j hij
      exact ((tensorRight ((F.obj (b : EInt)).X j)).map_isZero
        ((HomologicalComplex.eval C c i).map_isZero hz)).eq_of_src _ _
    exact ht.eq_of_src _ _
  · by_cases hb : b < 0
    · have hz : IsZero (F.obj (b : EInt)) := by
        simpa [F, stage, hb] using (HomologicalComplex.isZero_zero : IsZero O)
      have ht : IsZero (HomologicalComplex.tensorObj (F.obj (a : EInt)) (F.obj (b : EInt))) := by
        rw [IsZero.iff_id_eq_zero]
        apply HomologicalComplex.hom_ext
        intro k
        apply HomologicalComplex.mapBifunctor.hom_ext
        intro i j hij
        exact ((tensorLeft ((F.obj (a : EInt)).X i)).map_isZero
          ((HomologicalComplex.eval C c j).map_isZero hz)).eq_of_src _ _
      exact ht.eq_of_src _ _
    · by_cases hsum : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst a; subst b
        simpa [F, stage, μ, totalIso, Category.assoc,
          HomologicalComplex.tensorHom, HomologicalComplex.mapBifunctorMap] using zero_stage_vanish
      · have hpos : 1 ≤ a + b := by omega
        have hi : IsIso (F.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := by
          change IsIso (diagram.map (stageFunctor.map _))
          simp [stageFunctor, stage_top, stage_positive (a + b) hpos]
        letI := hi
        have hz : cokernel.π (F.map
            (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) = 0 :=
          (isZero_cokernel_of_epi _).eq_of_tgt _ _
        rw [hz]
        exact comp_zero

private abbrev P := CategoryTheory.Abelian.SpectralObject.intervalPairingOfFilteredMultiplication
  F F F (fun f => filtration_mono f) (fun f => filtration_mono f)
    (fun f => filtration_mono f) μ filtration_multiplication

private abbrev X := CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram F
  (fun f => filtration_mono f)
private abbrev Q := cokernel inclusion
private abbrev π : K ⟶ Q := cokernel.π inclusion
private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk inclusion π (cokernel.condition inclusion)
private lemma shortExact : S.ShortExact where
  mono_f := inclusion_mono
  epi_g := inferInstance
  exact := CategoryTheory.ShortComplex.exact_cokernel inclusion

private abbrev εMap : A ⟶ K.X (-1) := eqToHom (by simp [K])
private abbrev quotientRepresentative : A ⟶ Q.X (-1) := εMap ≫ π.f (-1)
private abbrev lowerRepresentative : A ⟶ F₀.X 0 :=
  doubleA ≫ (HomologicalComplex.singleObjXSelf c 0 A).inv

private lemma boundary_lift : lowerRepresentative ≫ inclusion.f 0 = εMap ≫ K.d (-1) 0 := by
  dsimp only [inclusion]
  rw [HomologicalComplex.mkHomFromSingle_f]
  simp [lowerRepresentative, εMap, K]

private lemma quotient_cycle : quotientRepresentative ≫ Q.d (-1) 0 = 0 := by
  have hc := π.comm (-1) 0
  have hz := HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
  change inclusion.f 0 ≫ π.f 0 = 0 at hz
  calc
    quotientRepresentative ≫ Q.d (-1) 0 = εMap ≫ K.d (-1) 0 ≫ π.f 0 := by
      simpa only [quotientRepresentative, Category.assoc] using
        congrArg (fun f => εMap ≫ f) hc
    _ = lowerRepresentative ≫ inclusion.f 0 ≫ π.f 0 :=
      (congrArg (fun f : A ⟶ K.X 0 => f ≫ π.f 0) boundary_lift).symm.trans
        (Category.assoc _ _ _)
    _ = 0 := by rw [hz]; exact comp_zero

private lemma rel_neg_one : c.Rel (-1) 0 := by change (-1 : ℤ) + 1 = 0; decide
private lemma next_neg_one : c.next (-1) = 0 := c.next_eq' rel_neg_one
private lemma next_zero : c.next 0 = 1 := c.next_eq' rfl
private lemma lower_cycle : lowerRepresentative ≫ F₀.d 0 1 = 0 := by
  rw [HomologicalComplex.single_obj_d]
  exact comp_zero

private abbrev qClass : A ⟶ Q.homology (-1) :=
  Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫ Q.homologyπ (-1)
private abbrev lowerCycle : A ⟶ F₀.cycles 0 :=
  F₀.liftCycles lowerRepresentative 1 next_zero lower_cycle
private abbrev lowerClass : A ⟶ F₀.homology 0 := lowerCycle ≫ F₀.homologyπ 0
private abbrev lowerIso := HomologicalComplex.singleObjHomologySelfIso c 0 A

private lemma represented_boundary : qClass ≫ shortExact.δ (-1) 0 rel_neg_one = lowerClass :=
  shortExact.δ_eq (-1) 0 rel_neg_one quotientRepresentative quotient_cycle εMap rfl
    lowerRepresentative boundary_lift 1 next_zero

private lemma lower_coordinate : lowerClass ≫ lowerIso.hom = doubleA := by
  change lowerCycle ≫ (F₀.homologyπ 0 ≫ lowerIso.hom) = doubleA
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  let e := HomologicalComplex.singleObjCyclesSelfIso c 0 A
  have h : lowerCycle = doubleA ≫ e.inv := by
    apply (cancel_mono (F₀.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
    exact HomologicalComplex.liftCycles_i F₀ lowerRepresentative 1 next_zero lower_cycle
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private abbrev a01 : (-1 : EInt) ⟶ 0 := homOfLE (by decide)
private abbrev a12 : (0 : EInt) ⟶ 1 := homOfLE (by decide)
private abbrev triple := mk₂ a01 a12
private abbrev T := CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence F triple
private lemma triple_shortExact : T.ShortExact :=
  CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence_shortExact F
    (fun f => filtration_mono f) triple

private def quotientSequenceMap : S ⟶ T where
  τ₁ := cokernel.π (F.map a01)
  τ₂ := cokernel.π (F.map (a01 ≫ a12))
  τ₃ := 𝟙 Q
  comm₁₂ := by
    change inclusion ≫ cokernel.π (F.map (a01 ≫ a12)) =
      cokernel.π (F.map a01) ≫ cokernel.map (F.map a01) (F.map (a01 ≫ a12))
        (𝟙 O) inclusion (by
          have hm : F.map a12 = inclusion := rfl
          rw [Category.id_comp, ← hm, ← F.map_comp])
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp]
  comm₂₃ := by
    change π ≫ 𝟙 Q = cokernel.π (F.map (a01 ≫ a12)) ≫
      cokernel.map (F.map (a01 ≫ a12)) inclusion (F.map a01) (𝟙 K) (by
        have hm : F.map a12 = inclusion := rfl
        rw [Category.comp_id, ← hm, F.map_comp])
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

private instance lower_comparison_iso : IsIso quotientSequenceMap.τ₁ := by
  have hz : IsZero (F.obj (-1 : EInt)) := by
    have hn : (-1 : EInt) < (0 : EInt) := by decide
    simpa only [F, stageFunctor, Functor.comp_obj, stage, if_pos hn] using
      (HomologicalComplex.isZero_zero : IsZero O)
  have hf : F.map a01 = 0 := hz.eq_of_src _ _
  change IsIso (cokernel.π (F.map a01))
  rw [hf]
  infer_instance

private abbrev lowerFactoryIso := asIso (HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0)
private abbrev lowerDecode : T.X₁.homology 0 ⟶ A :=
  lowerFactoryIso.inv ≫ lowerIso.hom
private abbrev δ : Q.homology (-1) ⟶ T.X₁.homology 0 :=
  X.intervalδ (-1) 0 (-1) 0 1 (by omega) (by omega) rel_neg_one

private lemma factory_boundary_transport : shortExact.δ (-1) 0 rel_neg_one ≫
    lowerFactoryIso.hom = δ := by
  have h := HomologicalComplex.HomologySequence.δ_naturality quotientSequenceMap
    shortExact triple_shortExact (-1) 0 rel_neg_one
  simpa only [quotientSequenceMap, HomologicalComplex.homologyMap_id,
    Category.id_comp] using h

private lemma boundary_coordinate : qClass ≫ δ ≫ lowerDecode = doubleA := by
  rw [← factory_boundary_transport]
  change qClass ≫ shortExact.δ (-1) 0 rel_neg_one ≫ lowerFactoryIso.hom ≫
    lowerFactoryIso.inv ≫ lowerIso.hom = _
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, represented_boundary]
  exact lower_coordinate

private lemma class_two_nonzero : qClass.hom (2 : R) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : A ⟶ A => f.hom (2 : R)) boundary_coordinate
  change lowerDecode.hom (δ.hom (qClass.hom (2 : R))) = doubleA.hom (2 : R) at hv
  rw [h, map_zero, map_zero] at hv
  change (0 : R) = 4 at hv
  exact (by decide : (0 : R) ≠ 4) hv

private lemma class_four_nonzero : qClass.hom (4 : R) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : A ⟶ A => f.hom (4 : R)) boundary_coordinate
  change lowerDecode.hom (δ.hom (qClass.hom (4 : R))) = doubleA.hom (4 : R) at hv
  rw [h, map_zero, map_zero] at hv
  change (0 : R) = 2 at hv
  exact (by decide : (0 : R) ≠ 2) hv

example : ¬ Module.Flat ℤ R := coefficient_not_flat
example : multiplication00.hom ((1 : R) ⊗ₜ[ℤ] 1) = 1 := by rfl
example : (K.d (-1) 0).hom ε = (2 : R) ∧ (K.d (-1) 0).hom ε ≠ 0 := by
  have h : (K.d (-1) 0).hom ε = (2 : R) := by
    change (1 : R) + 1 = 2
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  decide
example : qClass.hom (2 : R) ≠ 0 := class_two_nonzero
example : qClass.hom (4 : R) ≠ 0 := class_four_nonzero

private lemma tensorHom_identity (L M : CochainComplex C ℤ) :
    HomologicalComplex.tensorHom (𝟙 L) (𝟙 M) = 𝟙 (HomologicalComplex.tensorObj L M) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext (K₁ := L) (K₂ := M)
    (F := curriedTensor C) (c := c)
  intro i j hij
  simp only [HomologicalComplex.tensorHom, HomologicalComplex.ιTensorObj,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]

private lemma iota_tensor_map {L₁ L₂ M₁ M₂ : CochainComplex C ℤ}
    (f : L₁ ⟶ M₁) (g : L₂ ⟶ M₂) (n m k : ℤ) (hnm : n + m = k) :
    HomologicalComplex.ιTensorObj L₁ L₂ n m k hnm ≫
        (HomologicalComplex.tensorHom f g).f k =
      (f.f n ⊗ₘ g.f m) ≫ HomologicalComplex.ιTensorObj M₁ M₂ n m k hnm := by
  simpa only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorHom,
    curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc] using
      HomologicalComplex.ι_mapBifunctorMap f g (curriedTensor C) c n m k hnm

private abbrev e₀ := HomologicalComplex.singleObjXSelf c 0 A
private abbrev uMap : A ⟶ F₀.X 0 := e₀.inv
private abbrev kUnit : A ⟶ K.X 0 := eqToHom (by simp [K])

private lemma uMap_inclusion : uMap ≫ inclusion.f 0 = kUnit := by
  have hf : inclusion.f 0 = e₀.hom ≫ kUnit := by
    dsimp only [inclusion, e₀, kUnit]
    rw [HomologicalComplex.mkHomFromSingle_f]
  change e₀.inv ≫ inclusion.f 0 = kUnit
  rw [hf, Iso.inv_hom_id_assoc]

private abbrev L := T.X₁
private abbrev lπ : F₀ ⟶ L := quotientSequenceMap.τ₁
private lemma u_cycle : (uMap ≫ lπ.f 0) ≫ L.d 0 1 = 0 := by
  rw [Category.assoc, lπ.comm, ← Category.assoc, HomologicalComplex.single_obj_d,
    comp_zero, zero_comp]
private abbrev uCycle : A ⟶ L.cycles 0 := L.liftCycles (uMap ≫ lπ.f 0) 1 next_zero u_cycle
private abbrev uClass : A ⟶ L.homology 0 := uCycle ≫ L.homologyπ 0

private lemma uClass_decode : uClass ≫ lowerDecode = 𝟙 A := by
  let v := F₀.liftCycles uMap 1 next_zero (by
    rw [HomologicalComplex.single_obj_d]
    exact comp_zero)
  have hv : v = (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv := by
    apply (cancel_mono (F₀.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  have hc : v ≫ HomologicalComplex.cyclesMap quotientSequenceMap.τ₁ 0 = uCycle := by
    simpa only [v, uCycle, uMap, lπ, L] using
      HomologicalComplex.liftCycles_comp_cyclesMap (K := F₀) uMap 1 next_zero
        (by rw [HomologicalComplex.single_obj_d]; exact comp_zero)
        quotientSequenceMap.τ₁
  have hClass : uClass = lowerIso.inv ≫ lowerFactoryIso.hom := by
    calc
      _ = (v ≫ HomologicalComplex.cyclesMap quotientSequenceMap.τ₁ 0) ≫ L.homologyπ 0 :=
        congrArg (fun z => z ≫ L.homologyπ 0) hc.symm
      _ = v ≫ F₀.homologyπ 0 ≫ lowerFactoryIso.hom := by
        rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality]
      _ = _ := by
        rw [hv, ← Category.assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ]
  rw [hClass]
  simp only [lowerDecode, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

private lemma boundary_class : qClass ≫ δ = doubleA ≫ uClass := by
  apply (cancel_mono lowerDecode).1
  rw [Category.assoc, uClass_decode, Category.comp_id, boundary_coordinate]

private lemma finite_mul_10 :
    CategoryTheory.Abelian.SpectralObject.finiteMultiply F F F
        (fun f => filtration_mono f) μ filtration_multiplication 1 0 =
      HomologicalComplex.tensorHom (𝟙 K) inclusion ≫ globalMultiplication := by
  have h := CategoryTheory.Abelian.SpectralObject.finiteMultiply_comp F F F
    (fun f => filtration_mono f) μ filtration_multiplication 1 0
  change _ ≫ 𝟙 K = HomologicalComplex.tensorHom (𝟙 K) inclusion ≫
    (HomologicalComplex.tensorHom (𝟙 K) (𝟙 K) ≫ globalMultiplication ≫ 𝟙 K) at h
  simpa only [tensorHom_identity, Category.id_comp, Category.comp_id] using h

private lemma finite_mul_01 :
    CategoryTheory.Abelian.SpectralObject.finiteMultiply F F F
        (fun f => filtration_mono f) μ filtration_multiplication 0 1 =
      HomologicalComplex.tensorHom inclusion (𝟙 K) ≫ globalMultiplication := by
  have h := CategoryTheory.Abelian.SpectralObject.finiteMultiply_comp F F F
    (fun f => filtration_mono f) μ filtration_multiplication 0 1
  change _ ≫ 𝟙 K = HomologicalComplex.tensorHom inclusion (𝟙 K) ≫
    (HomologicalComplex.tensorHom (𝟙 K) (𝟙 K) ≫ globalMultiplication ≫ 𝟙 K) at h
  simpa only [tensorHom_identity, Category.id_comp, Category.comp_id] using h

private lemma raw_odd_unit :
    (εMap ⊗ₘ uMap) ≫ CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
      F F F (fun f => filtration_mono f) μ filtration_multiplication
        1 0 0 1 (by omega) (by omega) (-1) 0 (-1) rfl =
      multiplication10 ≫ quotientRepresentative := by
  have hPoint : (εMap ⊗ₘ kUnit) ≫ degreeProduct (-1) 0 (-1) rfl =
      multiplication10 ≫ εMap := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    simp [εMap, kUnit, degreeProduct, K, multiplication10, productBilinear, productValue,
      ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
      TensorProduct.lift.tmul]
  dsimp only [CategoryTheory.Abelian.SpectralObject.rawIntervalComponent,
    CategoryTheory.Abelian.SpectralObject.rawIntervalMultiply]
  rw [finite_mul_10]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  have hI := iota_tensor_map (𝟙 K) inclusion (-1) 0 (-1) rfl
  have hM := multiplicationComponent_summand (-1) 0 (-1) rfl
  have hRaw : (εMap ⊗ₘ uMap) ≫ HomologicalComplex.ιTensorObj K F₀ (-1) 0 (-1) rfl ≫
      (HomologicalComplex.tensorHom (𝟙 K) inclusion).f (-1) ≫
        globalMultiplication.f (-1) = multiplication10 ≫ εMap := by
    calc
      _ = (εMap ⊗ₘ uMap) ≫
          (HomologicalComplex.ιTensorObj K F₀ (-1) 0 (-1) rfl ≫
            (HomologicalComplex.tensorHom (𝟙 K) inclusion).f (-1)) ≫
          globalMultiplication.f (-1) := by simp only [Category.assoc]
      _ = (εMap ⊗ₘ uMap) ≫ ((𝟙 (K.X (-1)) ⊗ₘ inclusion.f 0) ≫
          HomologicalComplex.ιTensorObj K K (-1) 0 (-1) rfl) ≫
            globalMultiplication.f (-1) := by rw [hI, HomologicalComplex.id_f]
      _ = ((εMap ⊗ₘ uMap) ≫ (𝟙 (K.X (-1)) ⊗ₘ inclusion.f 0)) ≫
          (HomologicalComplex.ιTensorObj K K (-1) 0 (-1) rfl ≫
            globalMultiplication.f (-1)) := by simp only [Category.assoc]
      _ = (εMap ⊗ₘ kUnit) ≫ degreeProduct (-1) 0 (-1) rfl := by
        rw [tensorHom_comp_tensorHom, Category.comp_id, uMap_inclusion, hM]
      _ = _ := hPoint
  simpa only [quotientRepresentative, Category.assoc] using
    congrArg (fun z => z ≫ π.f (-1)) hRaw

private lemma raw_unit_odd :
    (uMap ⊗ₘ εMap) ≫ CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
      F F F (fun f => filtration_mono f) μ filtration_multiplication
        0 1 0 1 (by omega) (by omega) 0 (-1) (-1) rfl =
      multiplication01 ≫ quotientRepresentative := by
  have hPoint : (kUnit ⊗ₘ εMap) ≫ degreeProduct 0 (-1) (-1) rfl =
      multiplication01 ≫ εMap := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    simp [εMap, kUnit, degreeProduct, K, multiplication01, productBilinear, productValue,
      ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
      TensorProduct.lift.tmul]
  dsimp only [CategoryTheory.Abelian.SpectralObject.rawIntervalComponent,
    CategoryTheory.Abelian.SpectralObject.rawIntervalMultiply]
  rw [finite_mul_01]
  simp only [HomologicalComplex.comp_f, Category.assoc]
  have hI := iota_tensor_map inclusion (𝟙 K) 0 (-1) (-1) rfl
  have hM := multiplicationComponent_summand 0 (-1) (-1) rfl
  have hRaw : (uMap ⊗ₘ εMap) ≫ HomologicalComplex.ιTensorObj F₀ K 0 (-1) (-1) rfl ≫
      (HomologicalComplex.tensorHom inclusion (𝟙 K)).f (-1) ≫
        globalMultiplication.f (-1) = multiplication01 ≫ εMap := by
    calc
      _ = (uMap ⊗ₘ εMap) ≫
          (HomologicalComplex.ιTensorObj F₀ K 0 (-1) (-1) rfl ≫
            (HomologicalComplex.tensorHom inclusion (𝟙 K)).f (-1)) ≫
          globalMultiplication.f (-1) := by simp only [Category.assoc]
      _ = (uMap ⊗ₘ εMap) ≫ ((inclusion.f 0 ⊗ₘ 𝟙 (K.X (-1))) ≫
          HomologicalComplex.ιTensorObj K K 0 (-1) (-1) rfl) ≫
            globalMultiplication.f (-1) := by rw [hI, HomologicalComplex.id_f]
      _ = ((uMap ⊗ₘ εMap) ≫ (inclusion.f 0 ⊗ₘ 𝟙 (K.X (-1)))) ≫
          (HomologicalComplex.ιTensorObj K K 0 (-1) (-1) rfl ≫
            globalMultiplication.f (-1)) := by simp only [Category.assoc]
      _ = (kUnit ⊗ₘ εMap) ≫ degreeProduct 0 (-1) (-1) rfl := by
        rw [tensorHom_comp_tensorHom, Category.comp_id, uMap_inclusion, hM]
      _ = _ := hPoint
  simpa only [quotientRepresentative, Category.assoc] using
    congrArg (fun z => z ≫ π.f (-1)) hRaw

private abbrev p10 : Q.homology (-1) ⊗ L.homology 0 ⟶ Q.homology (-1) :=
  P.pair (-1) 0 (-1) 0 1 (-1) 0 0 1 rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private abbrev p01 : L.homology 0 ⊗ Q.homology (-1) ⟶ Q.homology (-1) :=
  P.pair 0 (-1) (-1) (-1) 0 0 1 0 1 rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma pair_odd_unit : (qClass ⊗ₘ uClass) ≫ p10 = multiplication10 ≫ qClass := by
  obtain ⟨hz, hrep⟩ :=
    CategoryTheory.Abelian.SpectralObject.intervalHomologyProduct_representative F F F
      (fun f => filtration_mono f) μ filtration_multiplication
      0 1 (-1) 0 0 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (-1) 0 (-1) rfl εMap uMap quotient_cycle u_cycle
  have hc : Q.liftCycles
      ((εMap ⊗ₘ uMap) ≫ CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
        F F F (fun f => filtration_mono f) μ filtration_multiplication
          1 0 0 1 (by omega) (by omega) (-1) 0 (-1) rfl) 0 next_neg_one hz =
      multiplication10 ≫ Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle := by
    apply (cancel_mono (Q.iCycles (-1))).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc,
      HomologicalComplex.liftCycles_i, raw_odd_unit]
  simpa only [p10, P,
    CategoryTheory.Abelian.SpectralObject.intervalPairingOfFilteredMultiplication_pair,
    qClass, uClass, uCycle, hc, Category.assoc] using hrep

private lemma pair_unit_odd : (uClass ⊗ₘ qClass) ≫ p01 = multiplication01 ≫ qClass := by
  obtain ⟨hz, hrep⟩ :=
    CategoryTheory.Abelian.SpectralObject.intervalHomologyProduct_representative F F F
      (fun f => filtration_mono f) μ filtration_multiplication
      (-1) 0 0 1 0 1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) 0 (-1) (-1) rfl uMap εMap u_cycle quotient_cycle
  have hc : Q.liftCycles
      ((uMap ⊗ₘ εMap) ≫ CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
        F F F (fun f => filtration_mono f) μ filtration_multiplication
          0 1 0 1 (by omega) (by omega) 0 (-1) (-1) rfl) 0 next_neg_one hz =
      multiplication01 ≫ Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle := by
    apply (cancel_mono (Q.iCycles (-1))).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc,
      HomologicalComplex.liftCycles_i, raw_unit_odd]
  simpa only [p01, P,
    CategoryTheory.Abelian.SpectralObject.intervalPairingOfFilteredMultiplication_pair,
    qClass, uClass, uCycle, hc, Category.assoc] using hrep

private abbrev leftBoundaryProduct : A ⊗ A ⟶ Q.homology (-1) :=
  ((qClass ≫ δ) ⊗ₘ qClass) ≫ p01
private abbrev rightBoundaryProduct : A ⊗ A ⟶ Q.homology (-1) :=
  (qClass ⊗ₘ (qClass ≫ δ)) ≫ p10

private lemma leftBoundaryProduct_formula : leftBoundaryProduct =
    (doubleA ⊗ₘ 𝟙 A) ≫ multiplication01 ≫ qClass := by
  dsimp only [leftBoundaryProduct]
  rw [boundary_class]
  have ht : (doubleA ⊗ₘ 𝟙 A) ≫ (uClass ⊗ₘ qClass) =
      (doubleA ≫ uClass) ⊗ₘ qClass := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [← ht, Category.assoc, pair_unit_odd]

private lemma rightBoundaryProduct_formula : rightBoundaryProduct =
    (𝟙 A ⊗ₘ doubleA) ≫ multiplication10 ≫ qClass := by
  dsimp only [rightBoundaryProduct]
  rw [boundary_class]
  have ht : (𝟙 A ⊗ₘ doubleA) ≫ (qClass ⊗ₘ uClass) =
      qClass ⊗ₘ (doubleA ≫ uClass) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [← ht, Category.assoc, pair_odd_unit]

private lemma leftBoundaryProduct_value :
    leftBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (2 : R) := by
  rw [leftBoundaryProduct_formula]
  simp [doubleA, multiplication01, productBilinear, productValue,
    ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]

private lemma rightBoundaryProduct_value :
    rightBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (2 : R) := by
  rw [rightBoundaryProduct_formula]
  simp [doubleA, multiplication10, productBilinear, productValue,
    ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
    TensorProduct.lift.tmul]

private lemma boundary_products_equal : leftBoundaryProduct = rightBoundaryProduct := by
  rw [leftBoundaryProduct_formula, rightBoundaryProduct_formula]
  congr 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp [doubleA, multiplication10, multiplication01, productBilinear, productValue,
    ModuleCat.hom_comp, ModuleCat.hom_tensorHom, TensorProduct.map_tmul,
    TensorProduct.lift.tmul] <;> ring

private abbrev alignedOutput : A ⊗ A ⟶ Q.homology (-1) :=
  (qClass ⊗ₘ qClass) ≫
    P.pair (-1) (-1) (-2) 0 1 0 1 1 2 rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ≫
    X.intervalδ (-2) (-1) 0 1 2 (by omega) (by omega) rfl

private lemma alignedOutput_formula : alignedOutput =
    leftBoundaryProduct - rightBoundaryProduct := by
  have hsign : (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 := by simp
  have h := congrArg (fun f => (qClass ⊗ₘ qClass) ≫ f)
    (P.boundary_aligned (-1) (-1) 1 1 1 (by omega))
  simpa [alignedOutput, leftBoundaryProduct, rightBoundaryProduct,
    δ, p01, p10, Preadditive.comp_add, Preadditive.comp_zsmul,
    ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
    hsign, neg_one_zsmul, sub_eq_add_neg] using h

private lemma alignedOutput_zero : alignedOutput = 0 := by
  rw [alignedOutput_formula, boundary_products_equal, sub_self]

example : ((qClass ⊗ₘ uClass) ≫ p10).hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (1 : R) := by
  rw [pair_odd_unit]
  rfl

example : ((uClass ⊗ₘ qClass) ≫ p01).hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (1 : R) := by
  rw [pair_unit_odd]
  rfl

example : leftBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (2 : R) :=
  leftBoundaryProduct_value
example : rightBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) = qClass.hom (2 : R) :=
  rightBoundaryProduct_value
example : leftBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [leftBoundaryProduct_value]
  exact class_two_nonzero
example : rightBoundaryProduct.hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [rightBoundaryProduct_value]
  exact class_two_nonzero
example : (leftBoundaryProduct - rightBoundaryProduct).hom ((1 : R) ⊗ₜ[ℤ] 1) = 0 := by
  rw [boundary_products_equal, sub_self]
  rfl
example : (leftBoundaryProduct + rightBoundaryProduct).hom ((1 : R) ⊗ₜ[ℤ] 1) =
    qClass.hom (4 : R) := by
  simp only [ModuleCat.hom_add, LinearMap.add_apply,
    leftBoundaryProduct_value, rightBoundaryProduct_value, ← map_add]
  congr 1
  decide
example : (leftBoundaryProduct + rightBoundaryProduct).hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  have h : (leftBoundaryProduct + rightBoundaryProduct).hom ((1 : R) ⊗ₜ[ℤ] 1) =
      qClass.hom (4 : R) := by
    simp only [ModuleCat.hom_add, LinearMap.add_apply,
      leftBoundaryProduct_value, rightBoundaryProduct_value, ← map_add]
    congr 1
    decide
  rw [h]
  exact class_four_nonzero
example : alignedOutput = 0 := alignedOutput_zero

private abbrev uWide : A ⟶ L.homology 0 := uClass
private abbrev restriction : L.homology 0 ⟶ L.homology 0 := X.intervalMap 0 (-2) 0 (-1) 0
  (by omega) (by omega) (by omega) le_rfl

private lemma restriction_id : restriction = 𝟙 (L.homology 0) := by
  have h : CategoryTheory.Abelian.SpectralObject.intervalComplexMap F
      (-2) 0 (-1) 0 (by omega) (by omega) (by omega) le_rfl = 𝟙 L := by
    change cokernel.map (0 : O ⟶ F₀) (0 : O ⟶ F₀) (𝟙 O) (𝟙 F₀)
        (by simp only [zero_comp, comp_zero]) =
      𝟙 (cokernel (0 : O ⟶ F₀))
    apply (cancel_epi (cokernel.π (0 : O ⟶ F₀))).1
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]
  change HomologicalComplex.homologyMap
    (CategoryTheory.Abelian.SpectralObject.intervalComplexMap F
      (-2) 0 (-1) 0 (by omega) (by omega) (by omega) le_rfl) 0 = _
  rw [h, HomologicalComplex.homologyMap_id]

private abbrev p10Wide : Q.homology (-1) ⊗ L.homology 0 ⟶ Q.homology (-1) :=
  P.pair (-1) 0 (-1) 0 1 (-2) 0 0 1 rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private abbrev p01Wide : L.homology 0 ⊗ Q.homology (-1) ⟶ Q.homology (-1) :=
  P.pair 0 (-1) (-1) (-2) 0 0 1 0 1 rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
private abbrev p00 : L.homology 0 ⊗ L.homology 0 ⟶ L.homology 0 :=
  P.pair 0 0 0 (-1) 0 (-1) 0 (-1) 0 rfl
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma p10Wide_eq : p10Wide = p10 := by
  have h := P.naturality (-1) 0 (-1)
    0 1 (-2) 0 0 1 0 1 (-1) 0 0 1 rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  simpa only [p10Wide, p10, restriction, restriction_id,
    CategoryTheory.Abelian.SpectralObject.intervalMap_id, id_tensorHom_id,
    Category.id_comp, Category.comp_id] using h.symm

private lemma p01Wide_eq : p01Wide = p01 := by
  have h := P.naturality 0 (-1) (-1)
    (-2) 0 0 1 0 1 (-1) 0 0 1 0 1 rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) le_rfl le_rfl le_rfl le_rfl le_rfl
  simpa only [p01Wide, p01, restriction, restriction_id,
    CategoryTheory.Abelian.SpectralObject.intervalMap_id, id_tensorHom_id,
    Category.id_comp, Category.comp_id] using h.symm

private abbrev firstBoundaryRoute : A ⊗ A ⟶ L.homology 0 :=
  ((qClass ≫ δ) ⊗ₘ (uWide ≫ restriction)) ≫ p00
private abbrev firstProductRoute : A ⊗ A ⟶ L.homology 0 :=
  (qClass ⊗ₘ uWide) ≫ p10Wide ≫ δ
private abbrev secondBoundaryRoute : A ⊗ A ⟶ L.homology 0 :=
  ((uWide ≫ restriction) ⊗ₘ (qClass ≫ δ)) ≫ p00
private abbrev secondProductRoute : A ⊗ A ⟶ L.homology 0 :=
  (uWide ⊗ₘ qClass) ≫ p01Wide ≫ δ

private lemma first_boundary_comparison : firstBoundaryRoute = firstProductRoute := by
  have h := congrArg (fun f => (qClass ⊗ₘ uWide) ≫ f)
    (P.boundary_left 0 0 0 0 2 2 (by omega) (by omega))
  simpa [firstBoundaryRoute, firstProductRoute, δ, restriction, p00, p10Wide,
    ← Category.assoc, tensorHom_comp_tensorHom] using h

private lemma second_boundary_comparison : secondBoundaryRoute = secondProductRoute := by
  have h := congrArg (fun f => (uWide ⊗ₘ qClass) ≫ f)
    (P.boundary_right 0 0 0 0 2 2 (by omega) (by omega))
  simpa [secondBoundaryRoute, secondProductRoute, δ, restriction, p00, p01Wide,
    ← Category.assoc, tensorHom_comp_tensorHom] using h

private lemma firstProductRoute_coordinate : firstProductRoute ≫ lowerDecode =
    multiplication10 ≫ doubleA := by
  dsimp only [firstProductRoute, uWide]
  rw [p10Wide_eq, ← Category.assoc, pair_odd_unit, Category.assoc, boundary_coordinate]

private lemma secondProductRoute_coordinate : secondProductRoute ≫ lowerDecode =
    multiplication01 ≫ doubleA := by
  dsimp only [secondProductRoute, uWide]
  rw [p01Wide_eq, ← Category.assoc, pair_unit_odd, Category.assoc, boundary_coordinate]

private lemma firstProductRoute_value :
    (firstProductRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) := by
  rw [firstProductRoute_coordinate]
  rfl
private lemma secondProductRoute_value :
    (secondProductRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) := by
  rw [secondProductRoute_coordinate]
  rfl

example : uWide ≫ restriction = uClass := by rw [restriction_id, Category.comp_id]
example : firstBoundaryRoute = firstProductRoute := first_boundary_comparison
example : secondBoundaryRoute = secondProductRoute := second_boundary_comparison
example : (firstProductRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) :=
  firstProductRoute_value
example : (firstBoundaryRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) := by
  rw [first_boundary_comparison]
  exact firstProductRoute_value
example : (secondProductRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) :=
  secondProductRoute_value
example : (secondBoundaryRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) = (2 : R) := by
  rw [second_boundary_comparison]
  exact secondProductRoute_value
example : (firstBoundaryRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [first_boundary_comparison, firstProductRoute_value]
  decide
example : (secondBoundaryRoute ≫ lowerDecode).hom ((1 : R) ⊗ₜ[ℤ] 1) ≠ 0 := by
  rw [second_boundary_comparison, secondProductRoute_value]
  decide

end MathlibExtTest.IntegralFilteredKoszulProduct

end
