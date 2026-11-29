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

import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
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
open scoped Classical ZeroObject TensorProduct

namespace FilteredKoszulModel

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev A : C := ModuleCat.of R R
private abbrev c := ComplexShape.up ℤ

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
  have h01 : Mono (diagram.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) := by
    change Mono (0 : O ⟶ F₀)
    infer_instance
  have h02 : Mono (diagram.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) := by
    change Mono ((0 : O ⟶ F₀) ≫ inclusion)
    infer_instance
  have h12 : Mono (diagram.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
    change Mono inclusion
    infer_instance
  have hle : i.val ≤ j.val := leOfHom f
  have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  rw [hf]
  fin_cases i <;> fin_cases j
  all_goals dsimp only at hle
  all_goals first
    | exact False.elim (by omega)
    | exact h01
    | exact h02
    | exact h12
    | exact (show Mono (diagram.map (𝟙 _)) from by
        rw [CategoryTheory.Functor.map_id]
        infer_instance)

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
  exact := CategoryTheory.ShortComplex.exact_cokernel inclusion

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
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h hx
  rw [h, map_zero] at hx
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
    change cokernel.π (0 : O ⟶ F₀) ≫
      cokernel.map (0 : O ⟶ F₀) ((0 : O ⟶ F₀) ≫ inclusion) (𝟙 O) inclusion
        (by simp only [Category.id_comp]) =
        inclusion ≫ cokernel.π ((0 : O ⟶ F₀) ≫ inclusion)
    exact cokernel.π_desc _ _ _
  comm₂₃ := by
    change cokernel.π ((0 : O ⟶ F₀) ≫ inclusion) ≫
      cokernel.map ((0 : O ⟶ F₀) ≫ inclusion) inclusion (0 : O ⟶ F₀) (𝟙 K)
        (by simp only [Category.comp_id]) =
        π ≫ 𝟙 Q
    simp only [cokernel.map, cokernel.π_desc, Category.id_comp, Category.comp_id]

private theorem rel_neg_one_zero : c.Rel (-1) 0 := by
  change (-1 : ℤ) + 1 = 0
  omega

private theorem factory_boundary_transport :
    shortExact.δ (-1) 0 (by rfl) ≫
      HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
    (Y.δ f01 f12 (-1) 0 (by rfl)) := by
  let dS : Q.homology (-1) ⟶ F₀.homology 0 := shortExact.δ (-1) 0 rel_neg_one_zero
  let dT : Q.homology (-1) ⟶ T.X₁.homology 0 := triple_shortExact.δ (-1) 0 rel_neg_one_zero
  have h : dS ≫ HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 =
      HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫ dT :=
    HomologicalComplex.HomologySequence.δ_naturality quotientSequenceMap
      shortExact triple_shortExact (-1) 0 rel_neg_one_zero
  have hid : HomologicalComplex.homologyMap (𝟙 Q) (-1) = 𝟙 (Q.homology (-1)) :=
    (HomologicalComplex.homologyFunctor C c (-1)).map_id Q
  have hright : HomologicalComplex.homologyMap (𝟙 Q) (-1) ≫ dT = dT :=
    (congrArg (fun f : Q.homology (-1) ⟶ Q.homology (-1) => f ≫ dT) hid).trans
      (Category.id_comp dT)
  change dS ≫ HomologicalComplex.homologyMap quotientSequenceMap.τ₁ 0 = dT
  exact h.trans hright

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
  let z : A ⟶ (Y.H 0).obj (mk₁ f01) := factoryCycleClass ≫ Y.δ f01 f12 (-1) 0 (by rfl)
  let post : (Y.H 0).obj (mk₁ f01) ⟶ A := lowerFactoryIso.inv ≫ lowerHomologyIso.hom
  have hc := congrArg (fun f : A ⟶ A => f.hom (1 : R)) factory_boundary_coordinate
  change post.hom (z.hom (1 : R)) = (2 : R) at hc
  change z.hom (1 : R) = 0 at h
  rw [h, map_zero] at hc
  exact (by decide : (0 : R) ≠ 2) hc

private def productValue (i j : ℤ) (a b : R) : R :=
  if i = -1 ∧ j = -1 then 0 else a * b

private def productBilinear (i j : ℤ) : R →ₗ[R] R →ₗ[R] R :=
  LinearMap.mk₂ R (productValue i j)
    (by intro a b z; unfold productValue; split_ifs <;> simp [add_mul])
    (by intro r a b; unfold productValue; split_ifs <;> simp [mul_assoc])
    (by intro a b z; unfold productValue; split_ifs <;> simp [mul_add])
    (by intro r a b; unfold productValue; split_ifs <;> simp [mul_assoc, mul_left_comm])

private abbrev multiplication00 : MonoidalCategory.tensorObj A A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (R := R) (productBilinear 0 0))
private abbrev multiplication10 : MonoidalCategory.tensorObj A A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (R := R) (productBilinear (-1) 0))
private abbrev multiplication01 : MonoidalCategory.tensorObj A A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (R := R) (productBilinear 0 (-1)))
private abbrev multiplication11 : MonoidalCategory.tensorObj A A ⟶ A :=
  ModuleCat.ofHom (TensorProduct.lift (R := R) (productBilinear (-1) (-1)))

example : multiplication00.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication10.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication01.hom ((1 : R) ⊗ₜ[R] 1) = 1 := by rfl
example : multiplication11.hom ((1 : R) ⊗ₜ[R] 1) = 0 := by rfl

private theorem odd_leibniz (a b : R) :
    productValue 0 (-1) (2 * a) b - productValue (-1) 0 a (2 * b) = 0 := by
  simp [productValue] <;> ring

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

end FilteredKoszulModel
