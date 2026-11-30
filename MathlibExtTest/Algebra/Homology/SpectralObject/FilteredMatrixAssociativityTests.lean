/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairingCoherence
import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairingUnit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Filtered matrix products over the integers

The coefficient object is the integer module of two-by-two matrices over `ZMod 6`.
Matrix multiplication is genuinely integer-bilinear and noncommutative. The unit map is
`ℤ → Matrix (Fin 2) (Fin 2) (ZMod 6)`, sending an integer to its scalar identity matrix;
the matrix coefficient object is not identified with the integer tensor unit.

The actual single complex and its zero-to-constant filtration feed the filtered product
factory. Matrix associativity supplies the native chain identity, and the new coherence
and unit APIs derive interval/page laws. The concrete interval product retains order,
negative coefficients and a nonzero triple product. All comparisons come from native
single-complex and cokernel universal properties.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject
open scoped Classical TensorProduct Matrix ZeroObject

namespace FilteredMatrixAssociativityTests

private abbrev R := ZMod 6
private abbrev Mat := Matrix (Fin 2) (Fin 2) R
private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ Mat
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj A
private abbrev s : K.X 0 ≅ A := HomologicalComplex.singleObjXSelf c 0 A

private def mulLeftAdd (a : Mat) : Mat →+ Mat where
  toFun b := a * b
  map_zero' := mul_zero a
  map_add' b d := mul_add a b d

private def mulAdd : Mat →+ (Mat →ₗ[ℤ] Mat) where
  toFun a := (mulLeftAdd a).toIntLinearMap
  map_zero' := by ext b; simp [mulLeftAdd]
  map_add' a b := by ext d; simp [mulLeftAdd, add_mul]

private def multiply : A ⊗ A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift mulAdd.toIntLinearMap)

private lemma multiply_tmul (a b : Mat) : multiply.hom (a ⊗ₜ[ℤ] b) = a * b := rfl

private def coefficientUnit : 𝟙_ C ⟶ A :=
  ModuleCat.ofHom
    (AddMonoidHom.toIntLinearMap
      { toFun := fun n : ℤ => n • (1 : Mat)
        map_zero' := by simp
        map_add' := by intro n m; simp only [add_smul] })

private lemma multiply_associative :
    (multiply ⊗ₘ 𝟙 A) ≫ multiply =
      (α_ A A A).hom ≫ (𝟙 A ⊗ₘ multiply) ≫ multiply := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold
  intro a b d
  change (a * b) * d = a * (b * d)
  exact mul_assoc a b d

private lemma coefficient_leftUnit : (coefficientUnit ⊗ₘ 𝟙 A) ≫ multiply = (λ_ A).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro n a
  change (n • (1 : Mat)) * a = n • a
  simp only [smul_mul_assoc, one_mul]

private lemma coefficient_rightUnit : (𝟙 A ⊗ₘ coefficientUnit) ≫ multiply = (ρ_ A).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a n
  change a * (n • (1 : Mat)) = n • a
  simp only [mul_smul_comm, mul_one]

private def coefficientProduct (n m k : ℤ) (h : n + m = k) : K.X n ⊗ K.X m ⟶ K.X k :=
  if h0 : n = 0 ∧ m = 0 then by
    obtain ⟨rfl, rfl⟩ := h0
    have hk : k = 0 := by omega
    subst k
    exact (s.hom ⊗ₘ s.hom) ≫ multiply ≫ s.inv
  else 0

private def multiplicationComponent (k : ℤ) :
    (HomologicalComplex.tensorObj K K).X k ⟶ K.X k :=
  HomologicalComplex.mapBifunctorDesc (fun n m h => coefficientProduct n m k h)

private lemma tensor_d_zero (i j : ℤ) : (HomologicalComplex.tensorObj K K).d i j = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m h
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq' K K (curriedTensor C) c
    (i₁ := n) (i₁' := n + 1) rfl m j]
  rw [HomologicalComplex.mapBifunctor.d₂_eq' K K (curriedTensor C) c
    n (i₂ := m) (i₂' := m + 1) rfl j]
  simp only [K, HomologicalComplex.single_obj_d, Functor.map_zero, CategoryTheory.Limits.zero_app,
    zero_comp, smul_zero, add_zero]

private def μ : HomologicalComplex.tensorObj K K ⟶ K where
  f := multiplicationComponent
  comm' i j _ := by
    rw [tensor_d_zero, HomologicalComplex.single_obj_d]
    simp only [comp_zero, zero_comp]

private lemma ι_μ (n m k : ℤ) (h : n + m = k) :
    HomologicalComplex.ιTensorObj K K n m k h ≫ μ.f k = coefficientProduct n m k h :=
  HomologicalComplex.ι_mapBifunctorDesc _ n m h

private lemma coefficientProduct_zero : coefficientProduct 0 0 0 rfl =
    (s.hom ⊗ₘ s.hom) ≫ multiply ≫ s.inv := by
  simp only [coefficientProduct, dif_pos ⟨rfl, rfl⟩]

private lemma coefficientProduct_zero_associative :
    (coefficientProduct 0 0 0 rfl ⊗ₘ 𝟙 (K.X 0)) ≫ coefficientProduct 0 0 0 rfl =
      (α_ (K.X 0) (K.X 0) (K.X 0)).hom ≫
        (𝟙 (K.X 0) ⊗ₘ coefficientProduct 0 0 0 rfl) ≫ coefficientProduct 0 0 0 rfl := by
  have hp : coefficientProduct 0 0 0 rfl ≫ s.hom = (s.hom ⊗ₘ s.hom) ≫ multiply := by
    rw [coefficientProduct_zero]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [Category.comp_id] using pairing_associativity_of_mono
    (a := s.hom) (b := s.hom) (d₀ := s.hom) (x := s.hom) (y := s.hom)
    (l := s.hom) (q := s.hom)
    (f := coefficientProduct 0 0 0 rfl) (g := coefficientProduct 0 0 0 rfl)
    (h := coefficientProduct 0 0 0 rfl) (k := coefficientProduct 0 0 0 rfl)
    (f' := multiply) (g' := multiply) (h' := multiply) (k' := multiply)
    (c := 𝟙 _) (c' := 𝟙 _) hp hp hp hp (by simp)
    (by simpa only [Category.comp_id] using multiply_associative)

private lemma raw_associativity (n m k l : ℤ) (h : n + m + k = l) :
    (coefficientProduct n m (n + m) rfl ⊗ₘ 𝟙 (K.X k)) ≫
      coefficientProduct (n + m) k l h =
    (α_ (K.X n) (K.X m) (K.X k)).hom ≫
      (𝟙 (K.X n) ⊗ₘ coefficientProduct m k (m + k) rfl) ≫
      coefficientProduct n (m + k) l (by omega) := by
  by_cases hn : n = 0
  · subst n
    by_cases hm : m = 0
    · subst m
      by_cases hk : k = 0
      · subst k
        have hl : l = 0 := by omega
        subst l
        simpa only [zero_add] using coefficientProduct_zero_associative
      · simp [coefficientProduct, hk]
    · simp [coefficientProduct, hm]
  · simp [coefficientProduct, hn]

private lemma μ_associative :
    HomologicalComplex.tensorHom μ (𝟙 K) ≫ μ =
      (HomologicalComplex.associator K K K).hom ≫ HomologicalComplex.tensorHom (𝟙 K) μ ≫ μ := by
  apply HomologicalComplex.Hom.ext
  funext l
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro n m k h
  have ha := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (curriedAssociatorNatIso C) K K K c c c n m k l h
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C)
    K K K c c n m k (n + m) l rfl h]
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq (curriedTensor C) (curriedTensor C)
    K K K c c n m k (n + m) l rfl h] at ha
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq (curriedTensor C) (curriedTensor C)
    K K K c c c n m k (m + k) l rfl (by omega)] at ha
  simp only [HomologicalComplex.comp_f, Category.assoc]
  let eL := (HomologicalComplex.ιTensorObj K K n m (n + m) rfl ⊗ₘ 𝟙 (K.X k)) ≫
    HomologicalComplex.ιTensorObj (HomologicalComplex.tensorObj K K) K
      (n + m) k l h
  let eR := (𝟙 (K.X n) ⊗ₘ HomologicalComplex.ιTensorObj K K m k (m + k) rfl) ≫
    HomologicalComplex.ιTensorObj K (HomologicalComplex.tensorObj K K)
      n (m + k) l (by omega)
  have hα : eL ≫ (HomologicalComplex.associator K K K).hom.f l =
      (α_ (K.X n) (K.X m) (K.X k)).hom ≫ eR := by
    simpa only [eL, eR, tensorHom_id, id_tensorHom, Category.assoc] using ha
  have hleft :
      eL ≫ (HomologicalComplex.tensorHom μ (𝟙 K)).f l ≫ μ.f l =
      (coefficientProduct n m (n + m) rfl ⊗ₘ 𝟙 (K.X k)) ≫
        coefficientProduct (n + m) k l h := by
    dsimp only [eL]
    rw [Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
    simp only [HomologicalComplex.id_f, tensorHom_id, whiskerLeft_id, Category.assoc]
    rw [← comp_whiskerRight_assoc, ι_μ, ι_μ]
  have hright :
      eR ≫ (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l =
      (𝟙 (K.X n) ⊗ₘ coefficientProduct m k (m + k) rfl) ≫
        coefficientProduct n (m + k) l (by omega) := by
    dsimp only [eR]
    rw [Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
    simp only [HomologicalComplex.id_f, id_tensorHom, id_whiskerRight, Category.assoc]
    rw [← whiskerLeft_comp_assoc, ι_μ, ι_μ]
  have hTotal : eL ≫ (HomologicalComplex.tensorHom μ (𝟙 K)).f l ≫ μ.f l =
      eL ≫ (HomologicalComplex.associator K K K).hom.f l ≫
        (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l := by
    calc
      _ = (coefficientProduct n m (n + m) rfl ⊗ₘ 𝟙 (K.X k)) ≫
          coefficientProduct (n + m) k l h := hleft
      _ = (α_ (K.X n) (K.X m) (K.X k)).hom ≫
          (𝟙 (K.X n) ⊗ₘ coefficientProduct m k (m + k) rfl) ≫
            coefficientProduct n (m + k) l (by omega) := raw_associativity n m k l h
      _ = (α_ (K.X n) (K.X m) (K.X k)).hom ≫
          (eR ≫ (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l) :=
        congrArg (fun q => (α_ (K.X n) (K.X m) (K.X k)).hom ≫ q) hright.symm
      _ = ((α_ (K.X n) (K.X m) (K.X k)).hom ≫ eR) ≫
          (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l := by simp only [Category.assoc]
      _ = (eL ≫ (HomologicalComplex.associator K K K).hom.f l) ≫
          (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l :=
        congrArg (fun q => q ≫ (HomologicalComplex.tensorHom (𝟙 K) μ).f l ≫ μ.f l) hα.symm
      _ = _ := by simp only [Category.assoc]
  simpa only [eL, tensorHom_id, Category.assoc] using hTotal

private def stage (a : EInt) : CochainComplex C ℤ := if a < 0 then 0 else K

private def stageMap {a b : EInt} (f : a ⟶ b) : stage a ⟶ stage b :=
  if ha : a < 0 then
    if hb : b < 0 then by
      simp only [stage, if_pos ha, if_pos hb]
      exact 𝟙 _
    else by
      simp only [stage, if_pos ha, if_neg hb]
      exact 0
  else by
    have hb : ¬ b < 0 := fun hb => ha (lt_of_le_of_lt (leOfHom f) hb)
    simp only [stage, if_neg ha, if_neg hb]
    exact 𝟙 _

private def F : EInt ⥤ CochainComplex C ℤ where
  obj := stage
  map := stageMap
  map_id a := by
    by_cases ha : a < 0 <;> simp [stageMap, stage, ha]
  map_comp {a b d} f g := by
    by_cases ha : a < 0
    · by_cases hb : b < 0
      · by_cases hd : d < 0 <;> simp [stageMap, stage, ha, hb, hd]
      · have hd : ¬ d < 0 := fun hd => hb (lt_of_le_of_lt (leOfHom g) hd)
        simp [stageMap, stage, ha, hb, hd]
    · have hb : ¬ b < 0 := fun hb => ha (lt_of_le_of_lt (leOfHom f) hb)
      have hd : ¬ d < 0 := fun hd => hb (lt_of_le_of_lt (leOfHom g) hd)
      simp [stageMap, stage, ha, hb, hd]

private lemma F_mono {a b : EInt} (f : a ⟶ b) : Mono (F.map f) := by
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · change Mono (stageMap f)
      simp only [stageMap, dif_pos ha, dif_pos hb]
      infer_instance
    · change Mono (stageMap f)
      simp only [stageMap, dif_pos ha, dif_neg hb]
      exact ⟨fun f g _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩
  · have hb : ¬ b < 0 := fun hb => ha (lt_of_le_of_lt (leOfHom f) hb)
    change Mono (stageMap f)
    simp only [stageMap, dif_neg ha]
    infer_instance

private lemma F_top : F.obj ⊤ = K := by simp [F, stage]
private lemma F_zero : F.obj (0 : EInt) = K := by simp [F, stage]

private lemma tensorHom_zero_left
    {B D B' D' : CochainComplex C ℤ} (g : D ⟶ D') :
    HomologicalComplex.tensorHom (0 : B ⟶ B') g = 0 := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m h
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.zero_f, Functor.map_zero, CategoryTheory.Limits.zero_app,
    zero_comp, comp_zero]

private lemma tensorHom_zero_right
    {B D B' D' : CochainComplex C ℤ} (f : B ⟶ B') :
    HomologicalComplex.tensorHom f (0 : D ⟶ D') = 0 := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m h
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.zero_f, Functor.map_zero, CategoryTheory.Limits.zero_app,
    zero_comp, comp_zero]

private def filteredMultiplication :
    HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤) ⟶ F.obj ⊤ := by
  simpa only [F, stage, show ¬ (⊤ : EInt) < 0 by simp, if_false] using μ

private lemma filtration_preserved : MultiplicationPreservesFiltration F F F
    filteredMultiplication := by
  intro a b
  by_cases ha : (a : EInt) < 0
  · simp only [F, stageMap, dif_pos ha, show ¬ (⊤ : EInt) < 0 by simp, dif_neg]
    rw [tensorHom_zero_left]
    simp only [zero_comp]
  · by_cases hb : (b : EInt) < 0
    · simp only [F, stageMap, dif_pos hb, show ¬ (⊤ : EInt) < 0 by simp, dif_neg]
      rw [tensorHom_zero_right]
      simp only [zero_comp]
    · have ha0 : 0 ≤ a := by simpa using le_of_not_gt ha
      have hb0 : 0 ≤ b := by simpa using le_of_not_gt hb
      have hab : ¬ (((a + b : ℤ) : EInt) < 0) := by
        simpa using not_lt_of_ge (add_nonneg ha0 hb0)
      have hz : cokernel.π (𝟙 K) = 0 := by simpa using cokernel.condition (𝟙 K)
      simpa only [F, stage, stageMap, dif_neg ha, dif_neg hb, dif_neg hab,
        show ¬ (⊤ : EInt) < 0 by simp, if_false, HomologicalComplex.tensorHom,
        hz, comp_zero] using (show (0 : HomologicalComplex.tensorObj K K ⟶
          cokernel (𝟙 K)) = 0 from rfl)

private lemma filtered_associativity :
    HomologicalComplex.tensorHom filteredMultiplication (𝟙 (F.obj ⊤)) ≫
        filteredMultiplication =
      (HomologicalComplex.associator (F.obj ⊤) (F.obj ⊤) (F.obj ⊤)).hom ≫
        HomologicalComplex.tensorHom (𝟙 (F.obj ⊤)) filteredMultiplication ≫
          filteredMultiplication := by
  simpa only [filteredMultiplication, F, stage, show ¬ (⊤ : EInt) < 0 by simp, if_false]
    using μ_associative

private abbrev X := ofMonicComplexDiagram F (fun f => F_mono f)
private abbrev P := intervalPairingOfFilteredMultiplication F F F
  (fun f => F_mono f) (fun f => F_mono f) (fun f => F_mono f)
  filteredMultiplication filtration_preserved

private def e0 : 𝟙_ C ⟶ (F.obj (0 : EInt)).X 0 := by
  simpa only [F, stage, show ¬ (0 : EInt) < 0 by simp, if_false] using coefficientUnit ≫ s.inv

private lemma e0_closed : e0 ≫ (F.obj (0 : EInt)).d 0 1 = 0 := by
  simp only [F, stage, show ¬ (0 : EInt) < 0 by simp, if_false,
    K, HomologicalComplex.single_obj_d, comp_zero]

private lemma e0_top : e0 ≫
    (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0 = coefficientUnit ≫ s.inv := by
  simp only [F, stageMap, e0, show ¬ (0 : EInt) < 0 by simp,
    dif_neg, HomologicalComplex.id_f, Category.comp_id]

private lemma raw_leftUnit (n : ℤ) :
    ((e0 ≫ (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0) ⊗ₘ
        𝟙 ((F.obj ⊤).X n)) ≫
      HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) 0 n n (zero_add n) ≫
        filteredMultiplication.f n = (λ_ ((F.obj ⊤).X n)).hom := by
  by_cases hn : n = 0
  · subst n
    have hp : coefficientProduct 0 0 0 rfl ≫ s.hom = (s.hom ⊗ₘ s.hom) ≫ multiply := by
      rw [coefficientProduct_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hu := pairing_leftUnit_of_mono
      (a := s.hom) (b := s.hom) (d₀ := s.hom)
      (e := coefficientUnit ≫ s.inv) (e' := coefficientUnit)
      (f := coefficientProduct 0 0 0 rfl) (f' := multiply) (c := 𝟙 _) (c' := 𝟙 _)
      (by simp) hp (by simp) (by simpa only [Category.comp_id] using coefficient_leftUnit)
    simpa only [e0_top, filteredMultiplication, F, stage, show ¬ (⊤ : EInt) < 0 by simp,
      if_false, Category.assoc, ι_μ, Category.comp_id] using hu
  · have hz : IsZero (K.X n) := HomologicalComplex.isZero_single_obj_X c 0 A n hn
    exact hz.eq_of_tgt _ _

private lemma raw_rightUnit (n : ℤ) :
    (𝟙 ((F.obj ⊤).X n) ⊗ₘ
        (e0 ≫ (F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top))).f 0)) ≫
      HomologicalComplex.ιTensorObj (F.obj ⊤) (F.obj ⊤) n 0 n (add_zero n) ≫
        filteredMultiplication.f n = (ρ_ ((F.obj ⊤).X n)).hom := by
  by_cases hn : n = 0
  · subst n
    have hp : coefficientProduct 0 0 0 rfl ≫ s.hom = (s.hom ⊗ₘ s.hom) ≫ multiply := by
      rw [coefficientProduct_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hu := pairing_rightUnit_of_mono
      (a := s.hom) (b := s.hom) (d₀ := s.hom)
      (e := coefficientUnit ≫ s.inv) (e' := coefficientUnit)
      (f := coefficientProduct 0 0 0 rfl) (f' := multiply) (c := 𝟙 _) (c' := 𝟙 _)
      (by simp) hp (by simp) (by simpa only [Category.comp_id] using coefficient_rightUnit)
    simpa only [e0_top, filteredMultiplication, F, stage, show ¬ (⊤ : EInt) < 0 by simp,
      if_false, Category.assoc, ι_μ, Category.comp_id] using hu
  · have hz : IsZero (K.X n) := HomologicalComplex.isZero_single_obj_X c 0 A n hn
    exact hz.eq_of_tgt _ _

private abbrev Q : CochainComplex C ℤ := intervalComplex F (-1) 0 (by decide)

private def π : K ⟶ Q := by
  simpa only [F, stage, show ¬ (0 : EInt) < 0 by simp, if_false] using
    intervalComplexπ F (-1) 0 (by decide)

private instance π_isIso : IsIso π := by
  change IsIso (cokernel.π (0 : (0 : CochainComplex C ℤ) ⟶ K))
  infer_instance

private abbrev hIso : A ≅ Q.homology 0 :=
  (HomologicalComplex.singleObjHomologySelfIso c 0 A).symm.trans
    (asIso (HomologicalComplex.homologyMap π 0))

private lemma matrix_cycle : (s.inv ≫ π.f 0) ≫ Q.d 0 1 = 0 := by
  rw [Category.assoc, π.comm, ← Category.assoc, HomologicalComplex.single_obj_d]
  simp only [comp_zero, zero_comp]

private lemma matrix_lift :
    Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle =
      (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫
        HomologicalComplex.cyclesMap π 0 := by
  apply (cancel_mono (Q.iCycles 0)).1
  rw [HomologicalComplex.liftCycles_i, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]

private lemma hIso_hom : hIso.hom =
    Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle ≫ Q.homologyπ 0 := by
  rw [matrix_lift, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ]
  rfl

private lemma tensorHom_identity :
    HomologicalComplex.tensorHom (𝟙 K) (𝟙 K) =
      𝟙 (HomologicalComplex.tensorObj K K) := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m h
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

private lemma finite_zero_multiplication :
    finiteMultiply F F F (fun f => F_mono f) filteredMultiplication filtration_preserved 0 0 =
      μ := by
  have h := finiteMultiply_comp F F F (fun f => F_mono f)
    filteredMultiplication filtration_preserved 0 0
  change finiteMultiply F F F (fun f => F_mono f)
      filteredMultiplication filtration_preserved 0 0 ≫ 𝟙 K =
    HomologicalComplex.tensorHom (𝟙 K) (𝟙 K) ≫ μ at h
  simpa only [tensorHom_identity, Category.id_comp, Category.comp_id] using h

private lemma raw_zero_product :
    rawIntervalComponent F F F (fun f => F_mono f)
      filteredMultiplication filtration_preserved 0 0 (-1) 0 (by decide) (by decide)
      0 0 0 rfl =
    (s.hom ⊗ₘ s.hom) ≫ multiply ≫ s.inv ≫ π.f 0 := by
  simp only [rawIntervalComponent, rawIntervalMultiply, finite_zero_multiplication,
    HomologicalComplex.comp_f, Category.assoc]
  have hzero : F.map (homOfLE (show (((0 : ℤ) + 0 : ℤ) : EInt) ≤ 0 by decide)) = 𝟙 K := by
    simp [F, stageMap, stage]
  rw [hzero, HomologicalComplex.id_f, Category.id_comp]
  rw [← Category.assoc, ι_μ, coefficientProduct_zero]
  simp only [Category.assoc]

private abbrev pair : Q.homology 0 ⊗ Q.homology 0 ⟶ Q.homology 0 :=
  P.longPairTo 0 0 0 rfl 0 0 0 rfl 1 (by decide)

private lemma pair_relation : (hIso.hom ⊗ₘ hIso.hom) ≫ pair = multiply ≫ hIso.hom := by
  have h := intervalHomologyProduct_representative F F F (fun f => F_mono f)
    filteredMultiplication filtration_preserved (-1) 0 (-1) 0 (-1) 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    0 0 0 rfl s.inv s.inv matrix_cycle matrix_cycle
  let z := (s.inv ⊗ₘ s.inv) ≫ rawIntervalComponent F F F (fun f => F_mono f)
    filteredMultiplication filtration_preserved 0 0 (-1) 0 (by decide) (by decide)
    0 0 0 rfl
  have hz : z = multiply ≫ s.inv ≫ π.f 0 := by
    dsimp only [z]
    rw [raw_zero_product, ← Category.assoc, ← Category.assoc,
      tensorHom_comp_tensorHom]
    simp only [Iso.inv_hom_id, id_tensorHom_id, Category.id_comp, Category.assoc]
  have hzCycle : z ≫ Q.d 0 1 = 0 := by
    rw [hz, Category.assoc, Category.assoc, ← Category.assoc s.inv,
      matrix_cycle, comp_zero]
  have hlift : Q.liftCycles z 1 rfl hzCycle =
      multiply ≫ Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle := by
    apply (cancel_mono (Q.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc,
      HomologicalComplex.liftCycles_i, hz]
    simp only [Category.assoc]
  rw [hIso_hom]
  change ((Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle ≫ Q.homologyπ 0) ⊗ₘ
      (Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle ≫ Q.homologyπ 0)) ≫ pair = _
  have h' : ((Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle ≫ Q.homologyπ 0) ⊗ₘ
      (Q.liftCycles (s.inv ≫ π.f 0) 1 rfl matrix_cycle ≫ Q.homologyπ 0)) ≫ pair =
    Q.liftCycles z 1 rfl hzCycle ≫ Q.homologyπ 0 := h
  rw [h', hlift]
  simp only [Category.assoc]

private def classOf (a : Mat) : Q.homology 0 := hIso.hom.hom a

private lemma pair_apply (a b : Mat) :
    pair.hom (classOf a ⊗ₜ[ℤ] classOf b) = classOf (a * b) := by
  have h := congrArg (fun f : A ⊗ A ⟶ Q.homology 0 => f.hom (a ⊗ₜ[ℤ] b)) pair_relation
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, multiply_tmul, classOf] using h

private lemma classOf_injective : Function.Injective classOf :=
  (ModuleCat.mono_iff_injective hIso.hom).1 inferInstance

private lemma classOf_zero : classOf (0 : Mat) = 0 := map_zero hIso.hom.hom
private lemma classOf_neg (a : Mat) : classOf (-a) = -classOf a := map_neg hIso.hom.hom a

private abbrev e12 : Mat := !![0, 1; 0, 0]
private abbrev e21 : Mat := !![0, 0; 1, 0]
private abbrev e11 : Mat := !![1, 0; 0, 0]
private abbrev e22 : Mat := !![0, 0; 0, 1]

example : multiply.hom (e12 ⊗ₜ[ℤ] e21) = e11 := by
  rw [multiply_tmul]
  decide

example : multiply.hom (e21 ⊗ₜ[ℤ] e12) = e22 := by
  rw [multiply_tmul]
  decide

example : multiply.hom (e12 ⊗ₜ[ℤ] e21) ≠ multiply.hom (e21 ⊗ₜ[ℤ] e12) := by
  simp only [multiply_tmul]
  decide

example : HomologicalComplex.tensorHom μ (𝟙 K) ≫ μ =
    (HomologicalComplex.associator K K K).hom ≫ HomologicalComplex.tensorHom (𝟙 K) μ ≫ μ :=
  μ_associative

example : Mono (F.map (homOfLE (show (-1 : EInt) ≤ 0 by decide))) := F_mono _

example : MultiplicationPreservesFiltration F F F filteredMultiplication := filtration_preserved

example : IntervalPairing.longAssociativity P P P P (𝟙 X) 1 (by decide) :=
  intervalPairingOfFilteredMultiplication_longAssociativity F (fun f => F_mono f)
    filteredMultiplication filtration_preserved filtered_associativity 1 (by decide)

example : P.pageAssociativity 1 (by decide) :=
  intervalPairingOfFilteredMultiplication_pageAssociativity F (fun f => F_mono f)
    filteredMultiplication filtration_preserved filtered_associativity 1 (by decide)

example : pair.hom (classOf e12 ⊗ₜ[ℤ] classOf e21) = classOf e11 := by
  rw [pair_apply]
  congr 1
  decide

example : pair.hom (classOf e21 ⊗ₜ[ℤ] classOf e12) = classOf e22 := by
  rw [pair_apply]
  congr 1
  decide

example : pair.hom (classOf e12 ⊗ₜ[ℤ] classOf e21) ≠
    pair.hom (classOf e21 ⊗ₜ[ℤ] classOf e12) := by
  rw [pair_apply, pair_apply]
  intro h
  have h' := classOf_injective h
  exact (by decide : e12 * e21 ≠ e21 * e12) h'

example : pair.hom (pair.hom (classOf e12 ⊗ₜ[ℤ] classOf e21) ⊗ₜ[ℤ] classOf e12) =
    classOf e12 := by
  rw [pair_apply, pair_apply]
  congr 1
  decide

example : pair.hom (pair.hom (classOf e12 ⊗ₜ[ℤ] classOf e12) ⊗ₜ[ℤ] classOf e21) = 0 := by
  rw [pair_apply, pair_apply]
  have h : (e12 * e12) * e21 = 0 := by decide
  rw [h, classOf_zero]

example : pair.hom (pair.hom (classOf e12 ⊗ₜ[ℤ] classOf e21) ⊗ₜ[ℤ] classOf e12) ≠ 0 := by
  rw [pair_apply, pair_apply]
  intro h
  have h' := classOf_injective (h.trans classOf_zero.symm)
  exact (by decide : (e12 * e21) * e12 ≠ 0) h'

example : pair.hom (classOf e12 ⊗ₜ[ℤ] classOf (-e21)) = -classOf e11 := by
  rw [pair_apply, ← classOf_neg]
  congr 1
  decide

example : (filteredUnitIntervalClass F e0 e0_closed 1 (by decide) ⊗ₘ
    𝟙 (X.intervalH 0 (-1) 0 (by decide))) ≫ pair =
      (λ_ (X.intervalH 0 (-1) 0 (by decide))).hom :=
  filteredUnitIntervalClass_leftUnit F (fun f => F_mono f)
    filteredMultiplication filtration_preserved e0 e0_closed 1 (by decide)
    raw_leftUnit 0 0

example : (𝟙 (X.intervalH 0 (-1) 0 (by decide)) ⊗ₘ
    filteredUnitIntervalClass F e0 e0_closed 1 (by decide)) ≫ pair =
      (ρ_ (X.intervalH 0 (-1) 0 (by decide))).hom :=
  filteredUnitIntervalClass_rightUnit F (fun f => F_mono f)
    filteredMultiplication filtration_preserved e0 e0_closed 1 (by decide)
    raw_rightUnit 0 0

example : coefficientUnit.hom (6 : ℤ) = 0 ∧ (6 : ℤ) ≠ 0 := by
  constructor
  · change (6 : ℤ) • (1 : Mat) = 0
    decide
  · decide

example : classOf ((3 : ℤ) • e11) ≠ 0 := by
  intro h
  have h' := classOf_injective (h.trans classOf_zero.symm)
  exact (by decide : (3 : ℤ) • e11 ≠ 0) h'

example : (2 : ℤ) • classOf ((3 : ℤ) • e11) = 0 := by
  change (2 : ℤ) • hIso.hom.hom ((3 : ℤ) • e11) = 0
  rw [← map_smul]
  have h : (2 : ℤ) • ((3 : ℤ) • e11) = 0 := by decide
  rw [h, map_zero]

end FilteredMatrixAssociativityTests
