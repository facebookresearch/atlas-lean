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

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing
import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed.Braided
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.LinearAlgebra.BilinearMap

/-!
# A genuine torsion two-term filtered complex

The coefficient ring is ℤ/6. The complex has a degree−1 generator ε, a degree0 unit,
and differential dε=2. Its first nonzero filtration piece is the degree0 subcomplex;
its final piece is the whole complex. The inclusions are proved monic, so the general
quotient-complex factory supplies actual interval cohomology and exact sequences.
This private source client does not assume an IntervalPairing or a boundary output.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory
open scoped Classical ZeroObject TensorProduct

namespace FilteredKoszulModel

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := ModuleCat.of R R
private abbrev c := ComplexShape.up ℤ

private instance tensor_exists (L M : CochainComplex C ℤ) :
    HomologicalComplex.HasTensor L M := by
  change ∀ n : ℤ, HasCoproduct _
  intro n
  infer_instance

private abbrev K : CochainComplex C ℤ where
  X i := if i = -1 ∨ i = 0 then A else 0
  d i j := if h : i = -1 ∧ j = 0 then
    eqToHom (by simp [h.1]) ≫ (2 • 𝟙 A) ≫ eqToHom (by simp [h.2]) else 0
  shape i j hij := by
    by_cases h : i = -1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact False.elim (hij (by change (-1 : ℤ) + 1 = 0; omega))
    · simp only [dif_neg h]
  d_comp_d' i j k hij hjk := by
    by_cases h : i = -1 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      have h' : ¬ ((0 : ℤ) = -1 ∧ k = 0) := by omega
      simp only [dif_neg h', CategoryTheory.Limits.comp_zero]
    · simp only [dif_neg h, CategoryTheory.Limits.zero_comp]

private abbrev F₀ : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj A
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero

private def inclusion : F₀ ⟶ K := HomologicalComplex.mkHomFromSingle
  (eqToHom (by simp [K])) (by
    intro j hj
    have h0 : K.d 0 j = 0 := by simp [K]
    rw [h0]
    exact CategoryTheory.Limits.comp_zero)

private theorem inclusion_f_zero : inclusion.f 0 =
    (HomologicalComplex.singleObjXSelf c 0 A).hom ≫ (eqToHom (by simp [K]) : A ⟶ K.X 0) := by
  dsimp only [inclusion]
  exact HomologicalComplex.mkHomFromSingle_f _ _

private instance inclusion_mono : Mono inclusion := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = 0
  · subst i
    rw [inclusion_f_zero]
    infer_instance
  · have hz : IsZero (F₀.X i) := HomologicalComplex.isZero_single_obj_X c 0 A i hi
    exact ⟨fun f g _ => hz.eq_of_tgt _ _⟩

private instance zero_mono : Mono (0 : O ⟶ F₀) :=
  ⟨fun f g _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩

private abbrev diagram : Fin 3 ⥤ CochainComplex C ℤ := mk₂ (0 : O ⟶ F₀) inclusion

private theorem diagram_mono {i j : Fin 3} (f : i ⟶ j) : Mono (diagram.map f) := by
  have hij := leOfHom f
  have hf : f = homOfLE hij := Subsingleton.elim _ _
  rw [hf]
  fin_cases i <;> fin_cases j
  all_goals simp only [Fin.le_iff_val_le_val] at hij
  all_goals first
    | exact False.elim (by omega)
    | change Mono (𝟙 _); infer_instance
    | change Mono (0 : O ⟶ F₀); infer_instance
    | change Mono inclusion; infer_instance
    | change Mono ((0 : O ⟶ F₀) ≫ inclusion); infer_instance

private abbrev Y : CategoryTheory.Abelian.SpectralObject C (Fin 3) :=
  CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram diagram (fun f => diagram_mono f)

private abbrev ε : ↥(K.X (-1)) := (1 : R)
private abbrev unit : ↥(K.X 0) := (1 : R)

example : (K.d (-1) 0).hom ε = (2 : R) := by
  change (2 : R) * 1 = 2
  rfl

example : (K.d (-1) 0).hom ε ≠ 0 := by
  change (2 : R) * 1 ≠ 0
  decide

example : Mono inclusion := inferInstance

example : (CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence diagram
    (mk₂ (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).ShortExact :=
  CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence_shortExact diagram
    (fun f => diagram_mono f) _

example : (Y.H (-1)).obj (mk₁ (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) =
    (cokernel (diagram.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).homology (-1) := rfl

private abbrev Q := cokernel inclusion
private abbrev π : K ⟶ Q := cokernel.π inclusion
private abbrev S : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk inclusion π (cokernel.condition inclusion)

private theorem shortExact : S.ShortExact where
  mono_f := inclusion_mono
  epi_g := inferInstance
  exact := S.exact_of_g_is_cokernel (cokernelIsCokernel inclusion)

private abbrev εMap : A ⟶ K.X (-1) := eqToHom (by simp [K])
private abbrev quotientRepresentative : A ⟶ Q.X (-1) := εMap ≫ π.f (-1)
private abbrev lowerRepresentative : A ⟶ F₀.X 0 :=
  (2 • 𝟙 A) ≫ (HomologicalComplex.singleObjXSelf c 0 A).inv

private theorem quotient_cycle : quotientRepresentative ≫ Q.d (-1) 0 = 0 := by
  have hc := π.comm (-1) 0
  have hi : lowerRepresentative ≫ inclusion.f 0 = εMap ≫ K.d (-1) 0 := by
    rw [inclusion_f_zero]
    simp [lowerRepresentative, εMap, inclusion, K]
  have hz := HomologicalComplex.congr_hom (cokernel.condition inclusion) 0
  change inclusion.f 0 ≫ π.f 0 = 0 at hz
  calc
    quotientRepresentative ≫ Q.d (-1) 0 = εMap ≫ K.d (-1) 0 ≫ π.f 0 := by
      simpa only [quotientRepresentative, Category.assoc] using
        congrArg (fun f => εMap ≫ f) hc
    _ = lowerRepresentative ≫ inclusion.f 0 ≫ π.f 0 := by
      simpa only [Category.assoc] using congrArg (fun f => f ≫ π.f 0) hi.symm
    _ = 0 := by rw [hz]; exact CategoryTheory.Limits.comp_zero

private theorem boundary_lift :
    lowerRepresentative ≫ inclusion.f 0 = εMap ≫ K.d (-1) 0 := by
  rw [inclusion_f_zero]
  simp [lowerRepresentative, εMap, inclusion, K]

private theorem next_neg_one : c.next (-1) = 0 := c.next_eq' rfl
private theorem next_zero : c.next 0 = 1 := c.next_eq' rfl

private theorem represented_boundary :
    Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫ Q.homologyπ (-1) ≫
      shortExact.δ (-1) 0 (by rfl) =
    F₀.liftCycles lowerRepresentative 1 next_zero (by
      change lowerRepresentative ≫ F₀.d 0 1 = 0
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0 := by
  exact shortExact.δ_eq (-1) 0 (by rfl) quotientRepresentative quotient_cycle εMap rfl
    lowerRepresentative boundary_lift 1 next_zero

private abbrev lowerHomologyIso := HomologicalComplex.singleObjHomologySelfIso c 0 A

example : Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
    Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) =
    F₀.liftCycles lowerRepresentative 1 next_zero (by
      rw [HomologicalComplex.single_obj_d]
      exact CategoryTheory.Limits.comp_zero) ≫ F₀.homologyπ 0 := represented_boundary

private abbrev lowerCycle : A ⟶ F₀.cycles 0 :=
  F₀.liftCycles lowerRepresentative 1 next_zero (by
    rw [HomologicalComplex.single_obj_d]
    exact CategoryTheory.Limits.comp_zero)

private theorem lower_cycle_coordinate : lowerCycle ≫
    (HomologicalComplex.singleObjCyclesSelfIso c 0 A).hom = 2 • 𝟙 A := by
  have hl := HomologicalComplex.liftCycles_i F₀ lowerRepresentative 1 next_zero
    (by rw [HomologicalComplex.single_obj_d]; exact CategoryTheory.Limits.comp_zero)
  have hi := HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles c 0 A
  have hc : lowerCycle = (2 • 𝟙 A) ≫
      (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv := by
    apply (cancel_mono (F₀.iCycles 0)).1
    rw [Category.assoc, hi]
    exact hl
  rw [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem lower_homology_coordinate :
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom = 2 • 𝟙 A := by
  rw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  exact lower_cycle_coordinate

example : (lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom).hom (1 : R) = (2 : R) := by
  rw [lower_homology_coordinate]
  rfl

example : (lowerCycle ≫ F₀.homologyπ 0).hom (1 : R) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : A ⟶ A => f.hom (1 : R)) lower_homology_coordinate
  have hz : (lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom).hom (1 : R) = 0 := by
    change lowerHomologyIso.hom.hom ((lowerCycle ≫ F₀.homologyπ 0).hom (1 : R)) = 0
    rw [h, map_zero]
  rw [hz] at hx
  change (0 : R) = 2 at hx
  exact (by decide : (0 : R) ≠ 2) hx

example : (Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
    Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom).hom
      (1 : R) = (2 : R) := by
  have h := congrArg (fun f : A ⟶ F₀.homology 0 => f ≫ lowerHomologyIso.hom)
    represented_boundary
  change Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫
      Q.homologyπ (-1) ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom =
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom at h
  rw [h, lower_homology_coordinate]
  rfl

private abbrev f01 : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private abbrev f12 : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
private abbrev triple := mk₂ f01 f12
private abbrev T := CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence diagram triple

private theorem triple_shortExact : T.ShortExact :=
  CategoryTheory.Abelian.SpectralObject.intervalQuotientSequence_shortExact diagram
    (fun f => diagram_mono f) triple

private def quotientSequenceMap : S ⟶ T where
  τ₁ := cokernel.π (diagram.map f01)
  τ₂ := cokernel.π (diagram.map (f01 ≫ f12))
  τ₃ := 𝟙 Q
  comm₁₂ := by
    change cokernel.π (diagram.map f01) ≫ T.f =
      inclusion ≫ cokernel.π (diagram.map (f01 ≫ f12))
    change cokernel.π (0 : O ⟶ F₀) ≫
      cokernel.map (0 : O ⟶ F₀) ((0 : O ⟶ F₀) ≫ inclusion) (𝟙 O) inclusion
        (by simp only [Category.id_comp]) =
        inclusion ≫ cokernel.π ((0 : O ⟶ F₀) ≫ inclusion)
    simp only [cokernel.map, cokernel.π_desc]
  comm₂₃ := by
    change cokernel.π (diagram.map (f01 ≫ f12)) ≫ T.g = π ≫ 𝟙 Q
    change cokernel.π ((0 : O ⟶ F₀) ≫ inclusion) ≫
      cokernel.map ((0 : O ⟶ F₀) ≫ inclusion) inclusion (0 : O ⟶ F₀) (𝟙 K)
        (by simp only [Category.comp_id]) =
        cokernel.π inclusion ≫ 𝟙 Q
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

private theorem factory_boundary_transport :
    shortExact.δ (-1) 0 (by rfl) ≫
      HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
    (Y.δ f01 f12 (-1) 0 (by rfl)) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality quotientSequenceMap
    shortExact triple_shortExact (-1) 0 (by rfl)
  change shortExact.δ (-1) 0 (by rfl) ≫
    HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      triple_shortExact.δ (-1) 0 (by rfl)
  change shortExact.δ (-1) 0 (by rfl) ≫
    HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫
        triple_shortExact.δ (-1) 0 (by rfl) at h
  have hid : HomologicalComplex.homologyMap (𝟙 Q) (-1) = 𝟙 (Q.homology (-1)) :=
    (HomologicalComplex.homologyFunctor C c (-1)).map_id Q
  exact h.trans ((congrArg
    (fun f : Q.homology (-1) ⟶ Q.homology (-1) =>
      f ≫ triple_shortExact.δ (-1) 0 (by rfl)) hid).trans (Category.id_comp _))

example : shortExact.δ (-1) 0 (by rfl) ≫
    HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      Y.δ f01 f12 (-1) 0 (by rfl) := factory_boundary_transport

private instance first_comparison_isIso : IsIso quotientSequenceMap.τ₁ := by
  change IsIso (cokernel.π (0 : O ⟶ F₀))
  infer_instance

private abbrev lowerFactoryIso := asIso
  (HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0)

private abbrev factoryCycleClass : A ⟶ Q.homology (-1) :=
  Q.liftCycles quotientRepresentative 0 next_neg_one quotient_cycle ≫ Q.homologyπ (-1)

private theorem factory_boundary_coordinate :
    factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
      lowerFactoryIso.inv ≫ lowerHomologyIso.hom = 2 • 𝟙 A := by
  rw [← factory_boundary_transport]
  change factoryCycleClass ≫ shortExact.δ (-1) 0 (by rfl) ≫
    lowerFactoryIso.hom ≫ lowerFactoryIso.inv ≫ lowerHomologyIso.hom = _
  rw [Iso.hom_inv_id_assoc]
  have h := congrArg (fun f : A ⟶ F₀.homology 0 => f ≫ lowerHomologyIso.hom)
    represented_boundary
  change factoryCycleClass ≫ shortExact.δ (-1) 0 (by rfl) ≫ lowerHomologyIso.hom =
    lowerCycle ≫ F₀.homologyπ 0 ≫ lowerHomologyIso.hom at h
  exact h.trans lower_homology_coordinate

example : (factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
    lowerFactoryIso.inv ≫ lowerHomologyIso.hom).hom (1 : R) = (2 : R) := by
  rw [factory_boundary_coordinate]
  rfl

example : (factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl)).hom (1 : R) ≠ 0 := by
  intro h
  have hc := congrArg (fun f : A ⟶ A => f.hom (1 : R)) factory_boundary_coordinate
  have hz : (factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl) ≫
      lowerFactoryIso.inv ≫ lowerHomologyIso.hom).hom (1 : R) = 0 := by
    let δ₀ : Q.homology (-1) ⟶ T.X₁.homology 0 :=
      triple_shortExact.δ (-1) 0 (by rfl)
    let decode : T.X₁.homology 0 ⟶ A := lowerFactoryIso.inv ≫ lowerHomologyIso.hom
    have h₀ : (factoryCycleClass ≫ δ₀).hom (1 : R) = (0 : T.X₁.homology 0) := h
    change decode.hom ((factoryCycleClass ≫ δ₀).hom (1 : R)) = 0
    exact (congrArg decode.hom h₀).trans (map_zero decode.hom)
  rw [hz] at hc
  change (0 : R) = 2 at hc
  exact (by decide : (0 : R) ≠ 2) hc

private def productValue (i j : ℤ) (a b : R) : R :=
  if i = -1 ∧ j = -1 then 0 else a * b

private def productBilinear (i j : ℤ) : R →ₗ[R] R →ₗ[R] R :=
  LinearMap.mk₂ R (productValue i j)
    (by intro a b z; unfold productValue; split_ifs <;> simp [add_mul])
    (by intro r a b; unfold productValue; split_ifs <;> simp [mul_assoc])
    (by intro a b z; unfold productValue; split_ifs <;> simp [mul_add])
    (by intro r a b; unfold productValue; split_ifs <;> simp [mul_assoc, mul_left_comm])

private abbrev multiplication00 : (A ⊗ A) ⟶ A :=
  ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear 0 0))
private abbrev multiplication10 : (A ⊗ A) ⟶ A :=
  ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear (-1) 0))
private abbrev multiplication01 : (A ⊗ A) ⟶ A :=
  ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear 0 (-1)))
private abbrev multiplication11 : (A ⊗ A) ⟶ A :=
  ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear (-1) (-1)))

example : multiplication00.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication10.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication01.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication11.hom ((1 : R) ⊗ₜ[R] 1) = 0 := by rfl

private theorem odd_leibniz (a b : R) :
    productValue 0 (-1) (2 * a) b - productValue (-1) 0 a (2 * b) = 0 := by
  have h01 : ¬ ((0 : ℤ) = -1 ∧ (-1 : ℤ) = -1) := by decide
  have h10 : ¬ ((-1 : ℤ) = -1 ∧ (0 : ℤ) = -1) := by decide
  rw [productValue, if_neg h01, productValue, if_neg h10]
  ring

example : productValue 0 (-1) (2 * (1 : R)) 1 = 2 := by rfl
example : productValue (-1) 0 (1 : R) (2 * 1) = 2 := by rfl
example : productValue 0 (-1) (2 * (1 : R)) 1 ≠ 0 := by decide
example : productValue (-1) 0 (1 : R) (2 * 1) ≠ 0 := by decide
example : productValue 0 (-1) (2 * (1 : R)) 1 -
    productValue (-1) 0 (1 : R) (2 * 1) = 0 := odd_leibniz 1 1

private theorem odd_even_leibniz (a b : R) :
    2 * productValue (-1) 0 a b = productValue 0 0 (2 * a) b := by
  simp [productValue, mul_assoc]

private theorem even_odd_leibniz (a b : R) :
    2 * productValue 0 (-1) a b = productValue 0 0 a (2 * b) := by
  simp [productValue, mul_assoc, mul_left_comm]

example : 2 * productValue (-1) 0 (1 : R) 1 = productValue 0 0 (2 * 1) 1 :=
  odd_even_leibniz 1 1

example : 2 * productValue 0 (-1) (1 : R) 1 = productValue 0 0 1 (2 * 1) :=
  even_odd_leibniz 1 1

private def degreeProduct (i j k : ℤ) (hij : i + j = k) : K.X i ⊗ K.X j ⟶ K.X k := by
  by_cases hi : i = -1 ∨ i = 0
  · by_cases hj : j = -1 ∨ j = 0
    · by_cases hk : k = -1 ∨ k = 0
      · let x : K.X i ⟶ A := eqToHom (by simp [K, hi])
        let y : K.X j ⟶ A := eqToHom (by simp [K, hj])
        let z : A ⟶ K.X k := eqToHom (by simp [K, hk])
        let m : A ⊗ A ⟶ A :=
          ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear i j))
        exact (x ⊗ₘ y) ≫ m ≫ z
      · exact 0
    · exact 0
  · exact 0

private abbrev tensorK := HomologicalComplex.tensorObj K K

private def multiplicationComponent (k : ℤ) : tensorK.X k ⟶ K.X k :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := K) (K₂ := K) (F := curriedTensor C) (c := c)
    (fun i j hij => degreeProduct i j k (by exact hij))

private theorem multiplicationComponent_summand (i j k : ℤ) (hij : i + j = k) :
    HomologicalComplex.ιTensorObj K K i j k hij ≫ multiplicationComponent k =
      degreeProduct i j k hij :=
  HomologicalComplex.ι_mapBifunctorDesc _ i j hij

private theorem degreeProduct_leibniz (i j : ℤ) :
    degreeProduct i j (i + j) rfl ≫ K.d (i + j) (i + j + 1) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫
        degreeProduct (i + 1) j (i + j + 1) (by omega) +
      (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
        degreeProduct i (j + 1) (i + j + 1) (by omega)) := by
  by_cases hi : i = -1 ∨ i = 0
  · by_cases hj : j = -1 ∨ j = 0
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        apply LinearMap.ext
        intro a
        apply LinearMap.ext
        intro b
        simp [degreeProduct, K, productBilinear, productValue,
          ModuleCat.hom_comp, ModuleCat.hom_tensorHom,
          TensorProduct.map_tmul, TensorProduct.lift.tmul, neg_one_zsmul] <;> ring
    · have hzero : IsZero (K.X j) := by simpa [K, hj] using
        (CategoryTheory.Limits.isZero_zero C)
      have hsrc : IsZero ((K.X i ⊗ K.X j) : C) := by
        exact (tensorLeft (K.X i)).map_isZero hzero
      exact hsrc.eq_of_src _ _
  · have hzero : IsZero (K.X i) := by simpa [K, hi] using
      (CategoryTheory.Limits.isZero_zero C)
    have hsrc : IsZero ((K.X i ⊗ K.X j) : C) := by
      exact (tensorRight (K.X j)).map_isZero hzero
    exact hsrc.eq_of_src _ _

private theorem tensor_summand_d (i j k : ℤ) (hij : i + j = k) :
    HomologicalComplex.ιTensorObj K K i j k hij ≫ tensorK.d k (k + 1) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫
        HomologicalComplex.ιTensorObj K K (i + 1) j (k + 1) (by omega) +
      (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
        HomologicalComplex.ιTensorObj K K i (j + 1) (k + 1) (by omega)) := by
  dsimp only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorObj]
  rw [HomologicalComplex.mapBifunctor.d_eq, CategoryTheory.Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
  rw [HomologicalComplex.mapBifunctor.d₁_eq K K (curriedTensor C) c
    (show c.Rel i (i + 1) from rfl) j (k + 1) (by change (i + 1) + j = k + 1; omega)]
  rw [HomologicalComplex.mapBifunctor.d₂_eq K K (curriedTensor C) c
    i (show c.Rel j (j + 1) from rfl) (k + 1) (by change i + (j + 1) = k + 1; omega)]
  have hε₁ : TotalComplexShape.ε₁ c c c (i, j) = 1 := rfl
  have hε₂ : TotalComplexShape.ε₂ c c c (i, j) = i.negOnePow := rfl
  simp only [ComplexShape.ε₁, ComplexShape.ε₂, hε₁, hε₂,
    one_smul, Units.smul_def, curriedTensor_map_app, curriedTensor_obj_map,
    tensorHom_id, id_tensorHom]

private def globalMultiplication : tensorK ⟶ K where
  f := multiplicationComponent
  comm' k l hkl := by
    obtain rfl : l = k + 1 := hkl.symm
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    have hs : i + j = k := hij
    have hLeft : HomologicalComplex.ιTensorObj K K i j k hs ≫
        (multiplicationComponent k ≫ K.d k (k + 1)) =
      degreeProduct i j k hs ≫ K.d k (k + 1) := by
      rw [← Category.assoc, multiplicationComponent_summand]
    have hRight : HomologicalComplex.ιTensorObj K K i j k hs ≫
        (tensorK.d k (k + 1) ≫ multiplicationComponent (k + 1)) =
      (K.d i (i + 1) ⊗ₘ 𝟙 (K.X j)) ≫
        degreeProduct (i + 1) j (k + 1) (by omega) +
      (i.negOnePow : ℤ) • ((𝟙 (K.X i) ⊗ₘ K.d j (j + 1)) ≫
        degreeProduct i (j + 1) (k + 1) (by omega)) := by
      rw [← Category.assoc, tensor_summand_d]
      rw [CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.zsmul_comp]
      simp only [Category.assoc, multiplicationComponent_summand]
    have hp := degreeProduct_leibniz i j
    subst k
    exact hLeft.trans (hp.trans hRight.symm)

example : HomologicalComplex.ιTensorObj K K (-1) 0 (-1) (by omega) ≫
    globalMultiplication.f (-1) = degreeProduct (-1) 0 (-1) (by omega) :=
  multiplicationComponent_summand (-1) 0 (-1) (by omega)

private def stage (a : EInt) : Fin 3 :=
  if a < (0 : EInt) then 0 else if a = 0 then 1 else 2

private theorem stage_monotone : Monotone stage := by
  intro a b hab
  by_cases ha : a < (0 : EInt)
  · have hstage : stage a = 0 := by simp [stage, ha]
    rw [hstage]
    exact Fin.zero_le _
  · by_cases ha0 : a = (0 : EInt)
    · subst a
      by_cases hb0 : b = (0 : EInt)
      · subst b
        exact le_rfl
      · have hb : ¬ b < (0 : EInt) := not_lt.mpr hab
        simp [stage, hb, hb0]
    · have haNonneg : (0 : EInt) ≤ a := le_of_not_gt ha
      have hb : ¬ b < (0 : EInt) := by
        intro hblt
        exact ha (lt_of_le_of_lt hab hblt)
      have hb0 : b ≠ (0 : EInt) := by
        intro he
        have haLe : a ≤ (0 : EInt) := he ▸ hab
        exact ha0 (le_antisymm haLe haNonneg)
      simp [stage, ha, ha0, hb, hb0]

private def stageFunctor : EInt ⥤ Fin 3 where
  obj := stage
  map f := homOfLE (stage_monotone (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev filtration : EInt ⥤ CochainComplex C ℤ := stageFunctor ⋙ diagram

private theorem filtration_mono {a b : EInt} (f : a ⟶ b) : Mono (filtration.map f) :=
  diagram_mono (stageFunctor.map f)

private theorem stage_top : stage (⊤ : EInt) = 2 := by
  have ht : (⊤ : EInt) ≠ (0 : EInt) := by
    intro h
    exact WithBotTop.coe_ne_top (0 : ℤ) h.symm
  simp [stage, ht]
private theorem stage_zero : stage (0 : EInt) = 1 := by simp [stage]
private theorem stage_positive (a : ℤ) (ha : 1 ≤ a) : stage (a : EInt) = 2 := by
  have hnonneg : ¬ (a : EInt) < ((0 : ℤ) : EInt) := by
    rw [WithBotTop.coe_lt_coe]
    omega
  have hne : (a : EInt) ≠ ((0 : ℤ) : EInt) := by
    intro h
    have hz : a = 0 := WithBotTop.coe_injective h
    omega
  change (if (a : EInt) < ((0 : ℤ) : EInt) then 0 else
    if (a : EInt) = ((0 : ℤ) : EInt) then 1 else 2) = 2
  rw [if_neg hnonneg, if_neg hne]

private abbrev totalIso : filtration.obj ⊤ ≅ K := eqToIso (by
  change diagram.obj (stage ⊤) = K
  rw [stage_top]
  dsimp [diagram, ComposableArrows.mk₂, ComposableArrows.precomp])

private abbrev μ : HomologicalComplex.tensorObj (filtration.obj ⊤) (filtration.obj ⊤) ⟶
    filtration.obj ⊤ :=
  HomologicalComplex.tensorHom totalIso.hom totalIso.hom ≫ globalMultiplication ≫ totalIso.inv

private abbrev zeroStageMultiplication : HomologicalComplex.tensorObj F₀ F₀ ⟶ F₀ :=
  (HomologicalComplex.leftUnitor F₀).hom

private theorem zeroStageMultiplication_component :
    ((HomologicalComplex.singleObjXSelf c 0 A).inv ⊗ₘ
      (HomologicalComplex.singleObjXSelf c 0 A).inv) ≫
      HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫ zeroStageMultiplication.f 0 =
      (λ_ A).hom ≫ (HomologicalComplex.singleObjXSelf c 0 A).inv := by
  let e := HomologicalComplex.singleObjXSelf c 0 A
  let U := HomologicalComplex.leftUnitor F₀
  have hinv := HomologicalComplex.leftUnitor'_inv (C := C) (c := c) F₀ 0
  have hcomponent : U.inv.f 0 =
      (λ_ (F₀.X 0)).inv ≫ (e.inv ⊗ₘ 𝟙 (F₀.X 0)) ≫
        HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl := by
    simpa [U, HomologicalComplex.leftUnitor, e, tensorHom_id] using hinv
  have hunit : e.inv ≫ U.inv.f 0 = (λ_ A).inv ≫
      (e.inv ⊗ₘ e.inv) ≫ HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl := by
    rw [hcomponent, ← Category.assoc, leftUnitor_inv_naturality e.inv,
      ← id_tensorHom]
    rw [Category.assoc, ← Category.assoc (𝟙 A ⊗ₘ e.inv) (e.inv ⊗ₘ 𝟙 (F₀.X 0))]
    rw [tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
  have hround := HomologicalComplex.congr_hom U.inv_hom_id 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hround
  apply (cancel_epi ((λ_ A).inv)).1
  have h := congrArg (fun f : A ⟶ (HomologicalComplex.tensorObj F₀ F₀).X 0 =>
    f ≫ U.hom.f 0) hunit
  rw [Category.assoc, hround, Category.comp_id] at h
  simpa only [zeroStageMultiplication, U, Category.assoc,
    Iso.inv_hom_id_assoc] using h.symm

private theorem zeroStage_product : HomologicalComplex.tensorHom inclusion inclusion ≫
    globalMultiplication = zeroStageMultiplication ≫ inclusion := by
  apply HomologicalComplex.hom_ext
  intro k
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i
      subst j
      have hk : k = 0 := by exact hij.symm
      subst k
      let e := HomologicalComplex.singleObjXSelf c 0 A
      let w : A ⟶ K.X 0 := eqToHom (by simp [K])
      have hei : e.inv ≫ inclusion.f 0 = w := by
        rw [inclusion_f_zero]
        exact Iso.inv_hom_id_assoc e w
      have hi : HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
          (HomologicalComplex.tensorHom inclusion inclusion).f 0 =
        (inclusion.f 0 ⊗ₘ inclusion.f 0) ≫
          HomologicalComplex.ιTensorObj K K 0 0 0 rfl := by
        simpa only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorHom,
          curriedTensor_map_app, curriedTensor_obj_map, tensorHom_def, Category.assoc] using
          HomologicalComplex.ι_mapBifunctorMap inclusion inclusion (curriedTensor C) c
            0 0 0 rfl
      have hm : (ModuleCat.ofHom (R := R) (TensorProduct.lift (productBilinear 0 0)) :
          A ⊗ A ⟶ A) = (λ_ A).hom := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro a b
        rfl
      have hd : (w ⊗ₘ w) ≫ degreeProduct 0 0 0 rfl = (λ_ A).hom ≫ w := by
        simp [degreeProduct, K, w, hm]
      apply (cancel_epi (e.inv ⊗ₘ e.inv)).1
      change (e.inv ⊗ₘ e.inv) ≫
          (HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
            (HomologicalComplex.tensorHom inclusion inclusion).f 0 ≫
              globalMultiplication.f 0) =
        (e.inv ⊗ₘ e.inv) ≫
          (HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
            zeroStageMultiplication.f 0 ≫ inclusion.f 0)
      have hleft : (e.inv ⊗ₘ e.inv) ≫
          (HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
            (HomologicalComplex.tensorHom inclusion inclusion).f 0 ≫
              globalMultiplication.f 0) = (λ_ A).hom ≫ w := by
        calc
          _ = (e.inv ⊗ₘ e.inv) ≫ (inclusion.f 0 ⊗ₘ inclusion.f 0) ≫
              (HomologicalComplex.ιTensorObj K K 0 0 0 rfl ≫ globalMultiplication.f 0) := by
            have hpost := congrArg (fun f => (e.inv ⊗ₘ e.inv) ≫
              f ≫ globalMultiplication.f 0) hi
            simpa only [Category.assoc] using hpost
          _ = ((e.inv ≫ inclusion.f 0) ⊗ₘ (e.inv ≫ inclusion.f 0)) ≫
              degreeProduct 0 0 0 rfl := by
            rw [multiplicationComponent_summand]
            rw [← Category.assoc, ← tensorHom_comp_tensorHom]
          _ = _ := by rw [hei]; exact hd
      have hright : (e.inv ⊗ₘ e.inv) ≫
          (HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
            zeroStageMultiplication.f 0 ≫ inclusion.f 0) = (λ_ A).hom ≫ w := by
        calc
          _ = ((e.inv ⊗ₘ e.inv) ≫ HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
              zeroStageMultiplication.f 0) ≫ inclusion.f 0 := by simp only [Category.assoc]
          _ = ((λ_ A).hom ≫ e.inv) ≫ inclusion.f 0 :=
            congrArg (fun f => f ≫ inclusion.f 0) zeroStageMultiplication_component
          _ = _ := by rw [Category.assoc, hei]
      exact hleft.trans hright.symm
    · have hz : IsZero (F₀.X j) := HomologicalComplex.isZero_single_obj_X c 0 A j hj
      exact ((tensorLeft (F₀.X i)).map_isZero hz).eq_of_src _ _
  · have hz : IsZero (F₀.X i) := HomologicalComplex.isZero_single_obj_X c 0 A i hi
    exact ((tensorRight (F₀.X j)).map_isZero hz).eq_of_src _ _

private theorem filtration_multiplication :
    CategoryTheory.Abelian.SpectralObject.MultiplicationPreservesFiltration
      filtration filtration filtration μ := by
  intro a b
  by_cases ha : a < 0
  · have hz : IsZero (filtration.obj (a : EInt)) := by
      have hs : stage (a : EInt) = 0 := by
        simp only [stage, WithBotTop.coe_lt_coe, if_pos ha]
      change IsZero (diagram.obj (stage (a : EInt)))
      rw [hs]
      change IsZero O
      exact HomologicalComplex.isZero_zero
    have ht : IsZero (HomologicalComplex.tensorObj
        (filtration.obj (a : EInt)) (filtration.obj (b : EInt))) := by
      rw [IsZero.iff_id_eq_zero]
      apply HomologicalComplex.hom_ext
      intro k
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i j hij
      exact ((tensorRight ((filtration.obj (b : EInt)).X j)).map_isZero
        ((HomologicalComplex.eval C c i).map_isZero hz)).eq_of_src _ _
    exact ht.eq_of_src _ _
  · by_cases hb : b < 0
    · have hz : IsZero (filtration.obj (b : EInt)) := by
        have hs : stage (b : EInt) = 0 := by
          simp only [stage, WithBotTop.coe_lt_coe, if_pos hb]
        change IsZero (diagram.obj (stage (b : EInt)))
        rw [hs]
        change IsZero O
        exact HomologicalComplex.isZero_zero
      have ht : IsZero (HomologicalComplex.tensorObj
          (filtration.obj (a : EInt)) (filtration.obj (b : EInt))) := by
        rw [IsZero.iff_id_eq_zero]
        apply HomologicalComplex.hom_ext
        intro k
        apply HomologicalComplex.mapBifunctor.hom_ext
        intro i j hij
        exact ((tensorLeft ((filtration.obj (a : EInt)).X i)).map_isZero
          ((HomologicalComplex.eval C c j).map_isZero hz)).eq_of_src _ _
      exact ht.eq_of_src _ _
    · have hab : 0 ≤ a + b := by omega
      by_cases hzero : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst a
        subst b
        have hzero : HomologicalComplex.tensorHom inclusion inclusion ≫
            globalMultiplication ≫ cokernel.π inclusion = 0 := by
          rw [← Category.assoc, zeroStage_product, Category.assoc, cokernel.condition]
          exact CategoryTheory.Limits.comp_zero
        simpa [filtration, stageFunctor, stage, stage_top, stage_zero, diagram,
          ComposableArrows.mk₂, ComposableArrows.precomp, Precomp.obj, Precomp.map,
          μ, totalIso, Category.assoc, HomologicalComplex.tensorHom,
          HomologicalComplex.mapBifunctorMap] using hzero
      · have hpos : 1 ≤ a + b := by omega
        have hi : IsIso (filtration.map
            (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) := by
          change IsIso (diagram.map (stageFunctor.map _))
          simp [stageFunctor, stage_top, stage_positive (a + b) hpos]
        letI := hi
        have hz : cokernel.π (filtration.map
            (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))) = 0 :=
          (isZero_cokernel_of_epi _).eq_of_tgt _ _
        rw [hz]
        exact CategoryTheory.Limits.comp_zero

private abbrev actualIntervalPairing :=
  CategoryTheory.Abelian.SpectralObject.intervalPairingOfFilteredMultiplication
    filtration filtration filtration (fun f => filtration_mono f)
    (fun f => filtration_mono f) (fun f => filtration_mono f) μ filtration_multiplication

private abbrev zeroInterval :=
  CategoryTheory.Abelian.SpectralObject.intervalComplex filtration (-1) 0 (by omega)
private abbrev zeroIntervalπ : F₀ ⟶ zeroInterval :=
  CategoryTheory.Abelian.SpectralObject.intervalComplexπ filtration (-1) 0 (by omega)

private instance zeroIntervalπ_isIso : IsIso zeroIntervalπ := by
  change IsIso (cokernel.π (0 : O ⟶ F₀))
  infer_instance

private abbrev zeroIntervalIso : zeroInterval ≅ F₀ := (asIso zeroIntervalπ).symm
private abbrev zeroIntervalHomologyIso : zeroInterval.homology 0 ≅ A :=
  HomologicalComplex.homologyMapIso zeroIntervalIso 0 ≪≫ lowerHomologyIso

private abbrev zeroUnitClass : A ⟶ zeroInterval.homology 0 :=
  lowerHomologyIso.inv ≫ HomologicalComplex.homologyMap zeroIntervalπ 0

private abbrev unitCycle : A ⟶ zeroInterval.cycles 0 :=
  zeroInterval.liftCycles
    ((HomologicalComplex.singleObjXSelf c 0 A).inv ≫ zeroIntervalπ.f 0)
    1 next_zero (by
      rw [Category.assoc, zeroIntervalπ.comm 0 1, ← Category.assoc,
        HomologicalComplex.single_obj_d]
      simp)

private theorem unitCycle_homology : unitCycle ≫ zeroInterval.homologyπ 0 = zeroUnitClass := by
  have hsingle := HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ c 0 A
  have hnat := HomologicalComplex.homologyπ_naturality zeroIntervalπ 0
  have hlift := HomologicalComplex.liftCycles_comp_cyclesMap (K := F₀) (L := zeroInterval)
    (HomologicalComplex.singleObjXSelf c 0 A).inv 1 next_zero
    (by rw [HomologicalComplex.single_obj_d]; exact CategoryTheory.Limits.comp_zero)
    zeroIntervalπ
  have hcycle : F₀.liftCycles (HomologicalComplex.singleObjXSelf c 0 A).inv 1 next_zero
      (by rw [HomologicalComplex.single_obj_d]; exact CategoryTheory.Limits.comp_zero) =
      (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv := by
    apply (cancel_mono (F₀.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  have hunit : unitCycle = (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫
      HomologicalComplex.cyclesMap zeroIntervalπ 0 := by
    exact hlift.symm.trans (congrArg (fun f => f ≫
      HomologicalComplex.cyclesMap zeroIntervalπ 0) hcycle)
  calc
    unitCycle ≫ zeroInterval.homologyπ 0 =
      ((HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫
        HomologicalComplex.cyclesMap zeroIntervalπ 0) ≫ zeroInterval.homologyπ 0 :=
      congrArg (fun f => f ≫ zeroInterval.homologyπ 0) hunit
    _ = (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫
        (HomologicalComplex.cyclesMap zeroIntervalπ 0 ≫ zeroInterval.homologyπ 0) :=
      Category.assoc _ _ _
    _ = (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫
        (F₀.homologyπ 0 ≫ HomologicalComplex.homologyMap zeroIntervalπ 0) :=
      congrArg (fun f => (HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫ f) hnat.symm
    _ = ((HomologicalComplex.singleObjCyclesSelfIso c 0 A).inv ≫ F₀.homologyπ 0) ≫
        HomologicalComplex.homologyMap zeroIntervalπ 0 := (Category.assoc _ _ _).symm
    _ = zeroUnitClass := congrArg (fun f => f ≫
        HomologicalComplex.homologyMap zeroIntervalπ 0) hsingle

private theorem finiteMultiply_zero :
    CategoryTheory.Abelian.SpectralObject.finiteMultiply filtration filtration filtration
      (fun f => filtration_mono f) μ filtration_multiplication 0 0 = zeroStageMultiplication := by
  apply (cancel_mono inclusion).1
  have h := CategoryTheory.Abelian.SpectralObject.finiteMultiply_comp
    filtration filtration filtration (fun f => filtration_mono f) μ filtration_multiplication 0 0
  have hfinite : CategoryTheory.Abelian.SpectralObject.finiteMultiply
      filtration filtration filtration (fun f => filtration_mono f) μ
        filtration_multiplication 0 0 ≫ inclusion =
      HomologicalComplex.tensorHom inclusion inclusion ≫ globalMultiplication := by
    simpa [filtration, stageFunctor, stage, stage_top, stage_zero, diagram,
      ComposableArrows.mk₂, ComposableArrows.precomp, Precomp.obj, Precomp.map,
      μ, totalIso, Category.assoc, HomologicalComplex.tensorHom,
      HomologicalComplex.mapBifunctorMap] using h
  exact hfinite.trans zeroStage_product

private theorem raw_unit_product :
    ((HomologicalComplex.singleObjXSelf c 0 A).inv ⊗ₘ
      (HomologicalComplex.singleObjXSelf c 0 A).inv) ≫
      CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
        filtration filtration filtration (fun f => filtration_mono f) μ filtration_multiplication
          0 0 (-1) 0 (by omega) (by omega) 0 0 0 rfl =
    (λ_ A).hom ≫ (HomologicalComplex.singleObjXSelf c 0 A).inv ≫ zeroIntervalπ.f 0 := by
  let P := CategoryTheory.Abelian.SpectralObject.finiteMultiply
    filtration filtration filtration (fun f => filtration_mono f) μ filtration_multiplication 0 0
  have hf : P.f 0 = zeroStageMultiplication.f 0 :=
    HomologicalComplex.congr_hom finiteMultiply_zero 0
  have hs : (filtration.map (homOfLE (show (0 : EInt) ≤ 0 from le_rfl))).f 0 =
      𝟙 (F₀.X 0) := by
    exact (HomologicalComplex.congr_hom (filtration.map_id (0 : EInt)) 0).trans
      (HomologicalComplex.id_f _ _)
  change ((HomologicalComplex.singleObjXSelf c 0 A).inv ⊗ₘ
      (HomologicalComplex.singleObjXSelf c 0 A).inv) ≫
    HomologicalComplex.ιTensorObj F₀ F₀ 0 0 0 rfl ≫
      P.f 0 ≫ (filtration.map (homOfLE (show (0 : EInt) ≤ 0 from le_rfl))).f 0 ≫
        zeroIntervalπ.f 0 = _
  rw [hf, hs, Category.id_comp]
  exact congrArg (fun f => f ≫ zeroIntervalπ.f 0) zeroStageMultiplication_component

private theorem zeroInterval_unit_product :
    (zeroUnitClass ⊗ₘ zeroUnitClass) ≫
      actualIntervalPairing.pair 0 0 0 (-1) 0 (-1) 0 (-1) 0 rfl
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ≫
      zeroIntervalHomologyIso.hom = (λ_ A).hom := by
  change (zeroUnitClass ⊗ₘ zeroUnitClass) ≫
    CategoryTheory.Abelian.SpectralObject.intervalHomologyProduct
      filtration filtration filtration (fun f => filtration_mono f) μ filtration_multiplication
        (-1) 0 (-1) 0 (-1) 0 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) 0 0 0 rfl ≫ zeroIntervalHomologyIso.hom =
    (λ_ A).hom
  have hrep := CategoryTheory.Abelian.SpectralObject.intervalHomologyProduct_representative
    filtration filtration filtration (fun f => filtration_mono f) μ filtration_multiplication
    (-1) 0 (-1) 0 (-1) 0 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) 0 0 0 rfl
    (HomologicalComplex.singleObjXSelf c 0 A).inv
    (HomologicalComplex.singleObjXSelf c 0 A).inv
    (by simp [zeroIntervalπ, filtration, stage])
    (by simp [zeroIntervalπ, filtration, stage])
  obtain ⟨hz, hrep⟩ := hrep
  have hraw := raw_unit_product
  have hcycle : zeroInterval.liftCycles
      (((HomologicalComplex.singleObjXSelf c 0 A).inv ⊗ₘ
        (HomologicalComplex.singleObjXSelf c 0 A).inv) ≫
        CategoryTheory.Abelian.SpectralObject.rawIntervalComponent
          filtration filtration filtration (fun f => filtration_mono f) μ
            filtration_multiplication 0 0 (-1) 0 (by omega) (by omega) 0 0 0 rfl)
      1 next_zero hz = (λ_ A).hom ≫ unitCycle := by
    apply (cancel_mono (zeroInterval.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i]
    rw [Category.assoc, HomologicalComplex.liftCycles_i]
    exact hraw
  have hproduct : (zeroUnitClass ⊗ₘ zeroUnitClass) ≫
      CategoryTheory.Abelian.SpectralObject.intervalHomologyProduct
        filtration filtration filtration (fun f => filtration_mono f) μ
          filtration_multiplication (-1) 0 (-1) 0 (-1) 0 (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) 0 0 0 rfl =
      (λ_ A).hom ≫ zeroUnitClass := by
    simpa only [unitCycle_homology, hcycle, Category.assoc] using hrep
  rw [hproduct]
  have hchart : zeroUnitClass ≫ zeroIntervalHomologyIso.hom = 𝟙 A := by
    simp only [zeroUnitClass, zeroIntervalHomologyIso, Iso.trans_hom,
      HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMap_comp,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  rw [Category.assoc, hchart, Category.comp_id]

example : ((zeroUnitClass ⊗ₘ zeroUnitClass) ≫
    actualIntervalPairing.pair 0 0 0 (-1) 0 (-1) 0 (-1) 0 rfl
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ≫
    zeroIntervalHomologyIso.hom).hom ((1 : R) ⊗ₜ[R] 1) = (1 : R) := by
  rw [zeroInterval_unit_product]
  exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply 1 1

end FilteredKoszulModel
