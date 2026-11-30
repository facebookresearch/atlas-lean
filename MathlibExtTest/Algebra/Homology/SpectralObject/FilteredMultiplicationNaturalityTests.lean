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

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairingNaturality
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic

/-!
# Actual filtered output maps on torsion multiplication

The two-step filtration is zero below 0 and the degree 0 ℤ/6 complex otherwise. Its global
multiplication is the native tensor-unit product. The actual filtered transformations
times 2 and times 3 test derived filtration closure, quotient/spectral identity and composition
maps, and nonzero finite-product output 2. No naturality or product-compatibility conclusion is
supplied as a hypothesis.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject CategoryTheory.ComposableArrows
open scoped Classical ZeroObject TensorProduct

namespace FilteredMultiplicationNaturalityTests

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := ModuleCat.of R R
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj A
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero

private def cut (a : EInt) : Fin 2 := if a < (0 : EInt) then 0 else 1
private theorem cut_mono : Monotone cut := by
  intro a b hab
  unfold cut
  split_ifs with ha hb
  · exact le_rfl
  · decide
  · exact False.elim (ha (lt_of_le_of_lt hab hb))
  · exact le_rfl

private def cutFunctor : EInt ⥤ Fin 2 where
  obj := cut
  map f := homOfLE (cut_mono (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev F : EInt ⥤ CochainComplex C ℤ := cutFunctor ⋙ mk₁ (0 : O ⟶ K)
private theorem monic {i j : EInt} (f : i ⟶ j) : Mono (F.map f) := by
  have h := cut_mono (leOfHom f)
  generalize hi : cut i = i' at h ⊢
  generalize hj : cut j = j' at h ⊢
  fin_cases i' <;> fin_cases j'
  all_goals first
    | exact False.elim (by omega)
    | change Mono (𝟙 _); infer_instance
    | change Mono (0 : O ⟶ K)
      exact ⟨fun a b _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩

private abbrev topIso : F.obj ⊤ ≅ K := eqToIso (by simp [F, cutFunctor, cut])
private abbrev zeroIso : F.obj (0 : EInt) ≅ K := eqToIso (by simp [F, cutFunctor, cut])
private abbrev product : HomologicalComplex.tensorObj K K ⟶ K :=
  (HomologicalComplex.leftUnitor K).hom
private abbrev μ : HomologicalComplex.tensorObj (F.obj ⊤) (F.obj ⊤) ⟶ F.obj ⊤ :=
  HomologicalComplex.tensorHom topIso.hom topIso.hom ≫ product ≫ topIso.inv

private theorem tensor_isZero_left (X Y : CochainComplex C ℤ) [X.HasTensor Y]
    (hX : IsZero X) : IsZero (HomologicalComplex.tensorObj X Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  exact ((tensorRight (Y.X j)).map_isZero
    ((HomologicalComplex.eval C c i).map_isZero hX)).eq_of_src _ _

private theorem tensor_isZero_right (X Y : CochainComplex C ℤ) [X.HasTensor Y]
    (hY : IsZero Y) : IsZero (HomologicalComplex.tensorObj X Y) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  exact ((tensorLeft (X.X i)).map_isZero
    ((HomologicalComplex.eval C c j).map_isZero hY)).eq_of_src _ _

private theorem preserved : MultiplicationPreservesFiltration F F F μ := by
  intro a b
  by_cases ha : a < 0
  · have hz : IsZero (F.obj (a : EInt)) := by
      simpa [F, cutFunctor, cut, ha] using
        (HomologicalComplex.isZero_zero : IsZero (O : CochainComplex C ℤ))
    exact (tensor_isZero_left _ _ hz).eq_of_src _ _
  · by_cases hb : b < 0
    · have hz : IsZero (F.obj (b : EInt)) := by
        simpa [F, cutFunctor, cut, hb] using
          (HomologicalComplex.isZero_zero : IsZero (O : CochainComplex C ℤ))
      exact (tensor_isZero_right _ _ hz).eq_of_src _ _
    · have hs : ¬ ((a + b : ℤ) : EInt) < 0 := by simpa using
        (not_lt.mpr (by omega : 0 ≤ a + b))
      have hi : IsIso (F.map
          (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := by
        simp [F, cutFunctor, cut, hs]
      let _ := hi
      have hz : cokernel.π (F.map
          (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) = 0 :=
        (isZero_cokernel_of_epi _).eq_of_tgt _ _
      rw [hz]
      exact CategoryTheory.Limits.comp_zero

private abbrev γ : F ⟶ F := 𝟙 F + 𝟙 F
private abbrev θ : F ⟶ F := (3 : ℕ) • 𝟙 F

example : MultiplicationPreservesFiltration F F F (μ ≫ γ.app ⊤) :=
  MultiplicationPreservesFiltration.postcompose F F F F monic μ preserved γ

example : ofMonicComplexDiagramMap monic monic (𝟙 F) =
    𝟙 (ofMonicComplexDiagram F monic) := ofMonicComplexDiagramMap_id monic

example : ofMonicComplexDiagramMap monic monic (γ ≫ θ) =
    ofMonicComplexDiagramMap monic monic γ ≫ ofMonicComplexDiagramMap monic monic θ :=
  ofMonicComplexDiagramMap_comp monic monic monic γ θ

example : (intervalPairingOfFilteredMultiplication F F F monic monic monic μ preserved).IsCompatible
    (intervalPairingOfFilteredMultiplication F F F monic monic monic (μ ≫ γ.app ⊤)
      (MultiplicationPreservesFiltration.postcompose F F F F monic μ preserved γ))
    (𝟙 _) (𝟙 _) (ofMonicComplexDiagramMap monic monic γ) :=
  intervalPairing_postcompose_compatible F F F F monic monic monic monic μ preserved γ

private abbrev finite0 := finiteMultiply F F F monic μ preserved 0 0
private abbrev finite2 := finiteMultiply F F F monic (μ ≫ γ.app ⊤)
  (MultiplicationPreservesFiltration.postcompose F F F F monic μ preserved γ) 0 0

example : finite0 ≫ γ.app (0 : EInt) = finite2 :=
  finiteMultiply_postcompose F F F F monic monic μ preserved γ 0 0

private theorem γ_zero : γ.app (0 : EInt) = 𝟙 (F.obj (0 : EInt)) +
    𝟙 (F.obj (0 : EInt)) := rfl

private theorem γ_chart : zeroIso.inv ≫ γ.app (0 : EInt) ≫ zeroIso.hom =
    𝟙 K + 𝟙 K := by
  rw [γ_zero]
  simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

example : (zeroIso.inv ≫ γ.app (0 : EInt) ≫ zeroIso.hom).f 0 =
    𝟙 (K.X 0) + 𝟙 (K.X 0) := by
  exact HomologicalComplex.congr_hom γ_chart 0

private theorem finite0_chart :
    HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite0 ≫ zeroIso.hom = product := by
  have h := finiteMultiply_comp F F F monic μ preserved 0 0
  have ht : F.map (homOfLE (show (0 : EInt) ≤ ⊤ from le_top)) ≫ topIso.hom = zeroIso.hom := by
    simp [F, cutFunctor, cut, topIso, zeroIso]
  have hpost := congrArg (fun f =>
    HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ f ≫ topIso.hom) h
  simpa [finite0, μ, ht, Category.assoc, HomologicalComplex.tensorHom,
    HomologicalComplex.mapBifunctorMap] using hpost

private abbrev e₀ := HomologicalComplex.singleObjXSelf c 0 A
private abbrev unitPair : A ⊗ A ⟶ (HomologicalComplex.tensorObj K K).X 0 :=
  (e₀.inv ⊗ₘ e₀.inv) ≫ HomologicalComplex.ιTensorObj K K 0 0 0 rfl

private theorem unitPair_product : unitPair ≫ product.f 0 = (λ_ A).hom ≫ e₀.inv := by
  let U := HomologicalComplex.leftUnitor K
  have hinv := HomologicalComplex.leftUnitor'_inv (C := C) (c := c) K 0
  have hcomponent : U.inv.f 0 = (λ_ (K.X 0)).inv ≫ (e₀.inv ⊗ₘ 𝟙 (K.X 0)) ≫
      HomologicalComplex.ιTensorObj K K 0 0 0 rfl := by
    change (HomologicalComplex.leftUnitor' K).inv 0 = _
    simpa only [e₀, tensorHom_id] using hinv
  have hunit : e₀.inv ≫ U.inv.f 0 = (λ_ A).inv ≫ unitPair := by
    dsimp only [unitPair]
    rw [hcomponent, ← Category.assoc, leftUnitor_inv_naturality e₀.inv, ← id_tensorHom]
    rw [Category.assoc,
      ← Category.assoc (𝟙 A ⊗ₘ e₀.inv) (e₀.inv ⊗ₘ 𝟙 (K.X 0)),
      tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id, unitPair]
  have hround := HomologicalComplex.congr_hom U.inv_hom_id 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hround
  apply (cancel_epi ((λ_ A).inv)).1
  have h := congrArg (fun f : A ⟶ (HomologicalComplex.tensorObj K K).X 0 =>
    f ≫ U.hom.f 0) hunit
  rw [Category.assoc, hround, Category.comp_id] at h
  simpa only [unitPair, product, U, Category.assoc, Iso.inv_hom_id_assoc] using h.symm

example : (unitPair ≫
    (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite0 ≫ zeroIso.hom).f 0 ≫
      e₀.hom).hom ((1 : R) ⊗ₜ[R] 1) = (1 : R) := by
  rw [finite0_chart]
  rw [← Category.assoc, unitPair_product, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  simpa only [one_smul] using ModuleCat.MonoidalCategory.leftUnitor_hom_apply (R := R) 1 1

private theorem finite2_chart :
    HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom =
      product ≫ (𝟙 K + 𝟙 K) := by
  rw [← finiteMultiply_postcompose F F F F monic monic μ preserved γ 0 0]
  calc
    _ = (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite0 ≫ zeroIso.hom) ≫
        (zeroIso.inv ≫ γ.app (0 : EInt) ≫ zeroIso.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = product ≫ (𝟙 K + 𝟙 K) := by rw [finite0_chart, γ_chart]

private theorem finite2_unit : unitPair ≫
    (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom).f 0 ≫
      e₀.hom = (λ_ A).hom ≫ (𝟙 A + 𝟙 A) := by
  rw [finite2_chart]
  change unitPair ≫ product.f 0 ≫ (𝟙 (K.X 0) + 𝟙 (K.X 0)) ≫ e₀.hom = _
  rw [← Category.assoc, unitPair_product]
  simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id]

private theorem finite2_value : (unitPair ≫
    (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom).f 0 ≫
      e₀.hom).hom ((1 : R) ⊗ₜ[R] 1) = (2 : R) := by
  rw [finite2_unit]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul]
  rfl

example : (unitPair ≫
    (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom).f 0 ≫
      e₀.hom).hom ((1 : R) ⊗ₜ[R] 1) = (2 : R) := finite2_value

example : (unitPair ≫
    (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom).f 0 ≫
      e₀.hom).hom ((1 : R) ⊗ₜ[R] 1) ≠ 0 := by
  rw [finite2_value]
  decide

private theorem θ_chart : zeroIso.inv ≫ θ.app (0 : EInt) ≫ zeroIso.hom =
    (3 : ℕ) • 𝟙 K := by
  change zeroIso.inv ≫ (3 : ℕ) • 𝟙 (F.obj (0 : EInt)) ≫ zeroIso.hom = _
  simp only [CategoryTheory.Preadditive.comp_nsmul, CategoryTheory.Preadditive.nsmul_comp,
    Category.id_comp, Category.assoc, Iso.inv_hom_id]

private theorem θ_coordinate : e₀.inv ≫ (zeroIso.inv ≫ θ.app (0 : EInt) ≫
    zeroIso.hom).f 0 ≫ e₀.hom = (3 : ℕ) • 𝟙 A := by
  rw [HomologicalComplex.congr_hom θ_chart 0]
  change e₀.inv ≫ (3 : ℕ) • 𝟙 (K.X 0) ≫ e₀.hom = _
  simp only [CategoryTheory.Preadditive.comp_nsmul, CategoryTheory.Preadditive.nsmul_comp,
    Category.id_comp, Category.assoc, Iso.inv_hom_id]

example : (e₀.inv ≫ (zeroIso.inv ≫ θ.app (0 : EInt) ≫ zeroIso.hom).f 0 ≫ e₀.hom).hom
    ((unitPair ≫
      (HomologicalComplex.tensorHom zeroIso.inv zeroIso.inv ≫ finite2 ≫ zeroIso.hom).f 0 ≫
        e₀.hom).hom ((1 : R) ⊗ₜ[R] 1)) = 0 := by
  rw [θ_coordinate, finite2_value]
  change (3 : ℕ) • (2 : R) = 0
  decide

end FilteredMultiplicationNaturalityTests
