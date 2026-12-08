/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorHolimMilnorCoefficients
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
import MathlibExtTest.Algebra.Homology.NegativeTensorCompletionClients

/-!
# Actual polynomial homology values in the coefficient Milnor square

The weight module is the nonflat ℤ-module F₂[T], and the original mixed
operator is nonzero. A constant first-entry cycle gives a nonzero homology
class whose width-one reader returns T. After finite-projective ℤ²
coefficient change the reader uses native homology and the actual
finite-column tensor chart, independently of the new Milnor isomorphism.
Both full negative-product and native holim classes retain the value T.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.NegativeCyclicMilnorPolynomialClients

abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev U := FiniteProjectiveProductInverse.Ucat
abbrev Φ := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev F := Φ.mapHomologicalComplex (.up ℤ)
abbrev M := NegativeTensorCompletion.original
abbrev N := NegativeTensorCompletion.normalized
abbrev K₁ := FiniteColumns.complex M 1

def constant : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => NegativeCyclicCompletionFixture.torsion)
    (fun _ => 0) (fun _ => by simp)

theorem constant_d (i j : ℤ) : constant.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j; simp [constant]
  · exact constant.shape i j h

theorem width_one_d (i j : ℤ) : K₁.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    apply ModuleCat.hom_ext
    ext x t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    simp [K₁, FiniteColumns.complex, CochainComplex.of_d, FiniteColumns.differential,
      FiniteColumns.extend, FiniteColumns.restrict, NegativeCyclicCompletionFixture.raw_apply,
      NegativeCyclicCompletionFixture.previous]
  · exact K₁.shape i j h

/-- The original first-entry cycle section is fixed before any coefficient
or Milnor comparison. -/
def section : constant ⟶ M.complex :=
  CochainComplex.ofHom
    (fun _ => ModuleCat.ofHom
      { toFun x := NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion x
        map_add' := by intro x y; rfl
        map_smul' := by intro r x; rfl })
    (fun n => by
      rw [constant_d, zero_comp]
      apply ModuleCat.hom_ext
      ext x
      exact NegativeCyclicCompletionFixture.everywhere_cycle
        NegativeCyclicCompletionFixture.torsion x n)

/-- The original first polynomial entry of the actual width-one degree. -/
def rawRead : K₁.X 0 ⟶ NegativeCyclicCompletionFixture.torsion := ModuleCat.ofHom
  { toFun x := (x 0).1
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

/-- This source homology reader uses the original finite projection and
native zero-differential homology chart. -/
def sourceRead : M.complex.homology 0 ⟶ NegativeCyclicCompletionFixture.torsion :=
  homologyMap (FiniteColumns.projection M 1) 0 ≫
    (zeroDifferentialHomologyIso K₁ 0 width_one_d).hom ≫ rawRead

/-- The actual original homology class of the constant first-entry cycle. -/
def cycleClass (x : P) : M.complex.homology 0 :=
  homologyMap section 0 ((zeroDifferentialHomologyIso constant 0 constant_d).inv x)

theorem sourceRead_cycleClass (x : P) : sourceRead (cycleClass x) = x := by
  have h : (zeroDifferentialHomologyIso constant 0 constant_d).inv ≫
      homologyMap section 0 ≫ sourceRead = 𝟙 NegativeCyclicCompletionFixture.torsion := by
    simp only [sourceRead, Category.assoc, ← homologyMap_comp]
    rw [zeroDifferentialHomologyIso_naturality (section ≫ FiniteColumns.projection M 1)
      0 constant_d width_one_d, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply ModuleCat.hom_ext
    ext y
    rfl
  exact ConcreteCategory.congr_hom h x

theorem cycleClass_nonzero : cycleClass Polynomial.X ≠ 0 := by
  intro h
  have hh := congrArg (fun x => (sourceRead x).coeff 1) h
  rw [sourceRead_cycleClass] at hh
  norm_num at hh

/-- The first actual finite-dual-basis coefficient on polynomial tensors. -/
def coefficientRead : U ⊗[ℤ] P →ₗ[ℤ] P :=
  TensorProduct.FiniteProjective.read FiniteProjectiveProductInverse.coordinates
    (fun _ : Unit => P) 0 ()

/-- This target reader uses only native homology and the previously
constructed finite-column tensor chart, not the new sequence isomorphism. -/
def targetRead : N.complex.homology 0 ⟶ NegativeCyclicCompletionFixture.torsion :=
  homologyMap (FiniteColumns.projection N 1) 0 ≫
    homologyMap (TensorColumnCoefficients.stageIso U M N 1).inv 0 ≫
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Φ).app K₁).hom ≫
        Φ.map ((zeroDifferentialHomologyIso K₁ 0 width_one_d).hom ≫ rawRead) ≫
          ModuleCat.ofHom coefficientRead

/-- The actual new middle map returns the independently defined first
polynomial coordinate. -/
theorem middle_reader_calibration :
    TensorMilnorCoefficients.middleMap U M N 0 ≫ targetRead =
      Φ.map sourceRead ≫ ModuleCat.ofHom coefficientRead := by
  have hproj : TensorCoefficients.comparison U M N ≫ FiniteColumns.projection N 1 ≫
      (TensorColumnCoefficients.stageIso U M N 1).inv = F.map (FiniteColumns.projection M 1) := by
    rw [← Category.assoc, ← TensorColumnCoefficients.projection_naturality,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Φ).inv.naturality
    (FiniteColumns.projection M 1)
  simp only [TensorMilnorCoefficients.middleMap, targetRead, Category.assoc,
    ← homologyMap_comp]
  rw [hproj, ← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← Φ.map_comp]
  rfl

/-- The mapped original polynomial cycle is a nonzero actual target class. -/
def tensorClass : N.complex.homology 0 :=
  TensorMilnorCoefficients.middleMap U M N 0
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] cycleClass Polynomial.X)

theorem tensorClass_read : targetRead tensorClass = Polynomial.X := by
  have h := ConcreteCategory.congr_hom middle_reader_calibration
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] cycleClass Polynomial.X)
  simpa [tensorClass, coefficientRead, ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt,
    TensorProduct.map_tmul, sourceRead_cycleClass, TensorProduct.FiniteProjective.read_tmul,
    FiniteProjectiveProductInverse.coordinates, FiniteProjectiveProductInverse.e0,
    Module.FiniteDualBasis.coefficient] using h

theorem tensorClass_nonzero : tensorClass ≠ 0 := by
  intro h
  have hh := congrArg (fun x => (targetRead x).coeff 1) h
  rw [tensorClass_read] at hh
  norm_num at hh

/-- The native holim reader uses the actual original completion homology
isomorphism followed by the same finite-column reader. -/
def holimRead : (HomotopyCompletion.holim N).homology 0 ⟶ NegativeCyclicCompletionFixture.torsion :=
  (HomotopyCompletion.homologyIso N 0).inv ≫ targetRead

def holimTensorClass : (HomotopyCompletion.holim N).homology 0 :=
  TensorHolimMilnorCoefficients.middleMap U M N 0
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ]
      ((HomotopyCompletion.homologyIso M 0).hom (cycleClass Polynomial.X)))

theorem holimTensorClass_read : holimRead holimTensorClass = Polynomial.X := by
  have h : Φ.map (HomotopyCompletion.homologyIso M 0).hom ≫
      TensorHolimMilnorCoefficients.middleMap U M N 0 ≫ holimRead =
        TensorMilnorCoefficients.middleMap U M N 0 ≫ targetRead := by
    rw [← Category.assoc, TensorHolimMilnorCoefficients.completion_homology_square,
      holimRead, Category.assoc, Iso.hom_inv_id_assoc]
  have hx := ConcreteCategory.congr_hom h
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] cycleClass Polynomial.X)
  simpa [holimTensorClass, tensorClass, ModuleCat.tensorBifunctorAt,
    ModuleCat.tensorHomAt, TensorProduct.map_tmul, tensorClass_read] using hx

/-- The actual source substitution acts on the constant coefficient complex. -/
def constantCoefficientMap : constant ⟶ constant :=
  CochainComplex.ofHom (fun _ => NegativeCyclicCompletionFixture.coefficient)
    (fun n => by rw [constant_d, constant_d, comp_zero, zero_comp])

/-- The original cycle section preserves the actual polynomial substitution. -/
theorem section_coefficient_naturality :
    section ≫ NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient =
      constantCoefficientMap ≫ section := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext x i
  rfl

/-- The original nonflat polynomial class has the actual coefficient action. -/
theorem cycleClass_coefficient (x : P) :
    homologyMap (NegativeCyclicCompletionFixture.fullMap
      NegativeCyclicCompletionFixture.coefficient) 0 (cycleClass x) =
      cycleClass (NegativeCyclicCompletionFixture.coefficient x) := by
  let e := zeroDifferentialHomologyIso constant 0 constant_d
  have hz : e.inv ≫ homologyMap constantCoefficientMap 0 =
      NegativeCyclicCompletionFixture.coefficient ≫ e.inv := by
    apply (cancel_epi e.hom).1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have h := zeroDifferentialHomologyIso_naturality constantCoefficientMap 0
      constant_d constant_d
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h : e.inv ≫ homologyMap section 0 ≫
      homologyMap (NegativeCyclicCompletionFixture.fullMap
        NegativeCyclicCompletionFixture.coefficient) 0 =
      NegativeCyclicCompletionFixture.coefficient ≫ e.inv ≫ homologyMap section 0 := by
    rw [← homologyMap_comp, section_coefficient_naturality,
      homologyMap_comp, ← Category.assoc, hz, Category.assoc]
  exact ConcreteCategory.congr_hom h x

/-- The independent reader calibrates every actual polynomial coefficient
class, retaining the finite-dual-basis coordinate. -/
theorem tensor_reader (u : U) (x : P) :
    targetRead (TensorMilnorCoefficients.middleMap U M N 0 (u ⊗ₜ[ℤ] cycleClass x)) =
      u 0 • x := by
  have h := ConcreteCategory.congr_hom middle_reader_calibration (u ⊗ₜ[ℤ] cycleClass x)
  simpa [coefficientRead, ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt,
    TensorProduct.map_tmul, sourceRead_cycleClass, TensorProduct.FiniteProjective.read_tmul,
    FiniteProjectiveProductInverse.coordinates, Module.FiniteDualBasis.coefficient] using h

/-- The actual nonidentity coefficient and polynomial maps act on the
second original tensor coordinate before the Milnor edge is read. -/
def changedClass : N.complex.homology 0 :=
  homologyMap NegativeTensorCompletion.coefficientMap 0
    (TensorMilnorCoefficients.middleMap U M N 0
      (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] cycleClass Polynomial.X))

theorem middle_is_native :
    TensorMilnorCoefficients.middleMap U M N 0 =
      (TensorCoefficientNaturality.homologyIso (U := U) M 0).hom := by
  simp only [TensorMilnorCoefficients.middleMap, TensorCoefficients.comparison_model,
    homologyMap_id, Category.comp_id, TensorCoefficientNaturality.homologyIso, Iso.symm_hom]

theorem changedClass_formula :
    changedClass = TensorMilnorCoefficients.middleMap U M N 0
      ((FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1) ⊗ₜ[ℤ]
        cycleClass ((Polynomial.X : P) ^ 2 + Polynomial.X)) := by
  have he : FiniteProjectiveProductInverse.shear FiniteProjectiveProductInverse.e1 =
      FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1 := by
    ext j; fin_cases j <;> simp [FiniteProjectiveProductInverse.shear,
      FiniteProjectiveProductInverse.e0, FiniteProjectiveProductInverse.e1]
  have h := ConcreteCategory.congr_hom
    (TensorCoefficientNaturality.homologyIso_naturality NegativeTensorCompletion.shear
      M M (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) 0)
        (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] cycleClass Polynomial.X)
  simpa [changedClass, middle_is_native, NegativeTensorCompletion.coefficientMap,
    NegativeTensorCompletion.shear, TensorProduct.map_tmul, ModuleCat.tensorHomAt,
    he, cycleClass_coefficient, NegativeCyclicCompletionFixture.coefficient,
    NegativeCyclicCompletionFixture.substitution] using h.symm

theorem changedClass_read : targetRead changedClass = (Polynomial.X : P) ^ 2 + Polynomial.X := by
  rw [changedClass_formula, tensor_reader]
  simp [FiniteProjectiveProductInverse.e0, FiniteProjectiveProductInverse.e1]

theorem coefficient_homology_nonidentity :
    homologyMap NegativeTensorCompletion.coefficientMap 0 ≠ 𝟙 N.complex.homology 0 := by
  intro h
  have hh := congrArg (fun g =>
    (targetRead (g (TensorMilnorCoefficients.middleMap U M N 0
      (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] cycleClass Polynomial.X)))).coeff 2) h
  have hz := tensor_reader FiniteProjectiveProductInverse.e1 (Polynomial.X : P)
  change (targetRead changedClass).coeff 2 = _ at hh
  rw [changedClass_read] at hh
  norm_num [hz, FiniteProjectiveProductInverse.e1] at hh

example : targetRead changedClass = (Polynomial.X : P) ^ 2 + Polynomial.X := changedClass_read
example : (targetRead changedClass).coeff 2 = 1 := by rw [changedClass_read]; norm_num
example : homologyMap NegativeTensorCompletion.coefficientMap 0 ≠ 𝟙 N.complex.homology 0 :=
  coefficient_homology_nonidentity

example : ¬ Module.Flat ℤ P := NegativeCyclicCompletionFixture.polynomial_nonflat
example : cycleClass Polynomial.X ≠ 0 := cycleClass_nonzero
example : sourceRead (cycleClass Polynomial.X) = Polynomial.X := sourceRead_cycleClass Polynomial.X
example : tensorClass ≠ 0 := tensorClass_nonzero
example : targetRead tensorClass = Polynomial.X := tensorClass_read
example : holimRead holimTensorClass = Polynomial.X := holimTensorClass_read

example : (TensorMilnorCoefficients.leftIso U M N 0).hom ≫ CompletionMilnor.injection N 0 =
    Φ.map (CompletionMilnor.injection M 0) ≫ TensorMilnorCoefficients.middleMap U M N 0 :=
  TensorMilnorCoefficients.injection_square U M N 0

example : TensorMilnorCoefficients.middleMap U M N 0 ≫ CompletionMilnor.edge N 0 =
    Φ.map (CompletionMilnor.edge M 0) ≫ (TensorMilnorCoefficients.rightIso U M N 0).hom :=
  TensorMilnorCoefficients.edge_square U M N 0

example : (TensorMilnorCoefficients.leftIso U M N 0).hom ≫ CompletionMilnor.holimInjection N 0 =
    Φ.map (CompletionMilnor.holimInjection M 0) ≫ TensorHolimMilnorCoefficients.middleMap U M N 0 :=
  TensorHolimMilnorCoefficients.injection_square U M N 0

example : TensorHolimMilnorCoefficients.middleMap U M N 0 ≫ CompletionMilnor.holimEdge N 0 =
    Φ.map (CompletionMilnor.holimEdge M 0) ≫ (TensorMilnorCoefficients.rightIso U M N 0).hom :=
  TensorHolimMilnorCoefficients.edge_square U M N 0

end MathlibExtTest.NegativeCyclicMilnorPolynomialClients
