/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.PartialTotalCoefficientValues
public import MathlibExt.Algebra.Homology.PartialTotalHorizontal
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Signs and a nonexact coefficient functor

The independently constructed integer bicomplex has vertical identity
differentials. Its total differential has sign +1 in column zero and -1
in column one. Rational tensor coefficients and a universe lift retain
the nonzero values +2 and -2 after the actual coefficient comparison.

Tensoring with ZMod 2 and then lifting universes sends the injective
multiplication-by-two map of integers to zero on a nonzero object. That
functor cannot preserve homology, while every finite and completed
coefficient comparison supplied here is still an isomorphism. No
exactness or outcome-isomorphism premise enters these clients.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open PartialTotalCoefficientValues
open scoped TensorProduct

namespace PartialTotalCoefficientSignsAndNonexact

/-- The first column has its independently computed positive vertical sign. -/
theorem original_vertical_zero_coordinate :
    diskBicomplex.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫
        (diskBicomplex.total (ComplexShape.down ℕ)).d 1 0 ≫ totalCoordinate 0 0 0 =
      𝟙 ZModule := by
  have hv : (diskBicomplex.X 0).d 1 0 = 𝟙 ZModule := by
    simp [diskBicomplex, verticalDisk, ChainComplex.of_d]
  have hs : (ComplexShape.down ℕ).ε₂ (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (0, 1) = 1 := by decide
  rw [← Category.assoc, total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_zero_eq_zero diskBicomplex 1 0, zero_add]
  rw [diskBicomplex.d₂_eq (ComplexShape.down ℕ) 0
    (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 0 rfl,
    hs, one_smul, hv, Category.id_comp, ιTotal_totalCoordinate]
  all_goals simp

/-- The second column has its independently computed negative vertical sign. -/
theorem original_vertical_one_coordinate :
    diskBicomplex.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
        (diskBicomplex.total (ComplexShape.down ℕ)).d 2 1 ≫ totalCoordinate 1 0 1 =
      -(𝟙 ZModule) := by
  have hh : diskBicomplex.d 1 0 = 0 := by
    simp [diskBicomplex, ChainComplex.of_d]
  have hv : (diskBicomplex.X 1).d 1 0 = 𝟙 ZModule := by
    simp [diskBicomplex, verticalDisk, ChainComplex.of_d]
  have hs : (ComplexShape.down ℕ).ε₂ (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (1, 1) = (-1 : ℤˣ) := by decide
  rw [← Category.assoc, total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_succ_eq_horizontal diskBicomplex 0 1, hh]
  simp only [HomologicalComplex.zero_f_apply, zero_comp, zero_add]
  rw [diskBicomplex.d₂_eq (ComplexShape.down ℕ) 1
    (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 rfl,
    hs, hv, Category.id_comp, Linear.units_smul_comp, ιTotal_totalCoordinate]
  simp only [and_self, ite_true]
  change (-1 : ℤ) • (𝟙 ZModule) = -(𝟙 ZModule)
  exact neg_one_smul _

/-- The coefficient readout is tied to the original differential and
independently specified total coordinate. -/
theorem mapped_vertical_coordinate (p q n m : ℕ) (hn : p + q = n)
    (p' q' : ℕ) (a : ZModule ⟶ ZModule)
    (ha : diskBicomplex.ιTotal (ComplexShape.down ℕ) p q n hn ≫
      (diskBicomplex.total (ComplexShape.down ℕ)).d n m ≫ totalCoordinate p' q' m = a) :
    (mapBicomplex rationalCoefficients diskBicomplex).ιTotal
        (ComplexShape.down ℕ) p q n hn ≫
        ((mapBicomplex rationalCoefficients diskBicomplex).total
          (ComplexShape.down ℕ)).d n m ≫
        totalCoefficientComparisonX rationalCoefficients (ComplexShape.down ℕ)
          diskBicomplex m ≫ rationalCoefficients.map (totalCoordinate p' q' m) =
      rationalCoefficients.map a := by
  have hd := totalCoefficientComparisonX_d rationalCoefficients
    (ComplexShape.down ℕ) diskBicomplex n m
  calc
    _ = (mapBicomplex rationalCoefficients diskBicomplex).ιTotal
          (ComplexShape.down ℕ) p q n hn ≫
          (totalCoefficientComparisonX rationalCoefficients (ComplexShape.down ℕ)
            diskBicomplex n ≫
            rationalCoefficients.map ((diskBicomplex.total (ComplexShape.down ℕ)).d n m)) ≫
          rationalCoefficients.map (totalCoordinate p' q' m) := by
      simpa only [Category.assoc] using congrArg
        (fun f => (mapBicomplex rationalCoefficients diskBicomplex).ιTotal
          (ComplexShape.down ℕ) p q n hn ≫ f ≫
            rationalCoefficients.map (totalCoordinate p' q' m)) hd.symm
    _ = rationalCoefficients.map
        (diskBicomplex.ιTotal (ComplexShape.down ℕ) p q n hn ≫
          (diskBicomplex.total (ComplexShape.down ℕ)).d n m ≫
          totalCoordinate p' q' m) := by
      rw [← Category.assoc, ιTotal_totalCoefficientComparisonX]
      rw [rationalCoefficients.map_comp, rationalCoefficients.map_comp]
    _ = rationalCoefficients.map a := congrArg rationalCoefficients.map ha

/-- Rational coefficients retain the positive signed value in column zero. -/
theorem rational_vertical_zero (r : ℚ) :
    readTotal 0 0 0
      ((((mapBicomplex rationalCoefficients diskBicomplex).total
        (ComplexShape.down ℕ)).d 1 0).hom
        (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
          (ComplexShape.down ℕ) 0 1 1 rfl).hom (rationalUnit r))) = r := by
  have h := mapped_vertical_coordinate 0 1 1 0 rfl 0 0 (𝟙 ZModule)
    original_vertical_zero_coordinate
  have hv := congrArg (fun f : rationalCoefficients.obj ZModule ⟶
      rationalCoefficients.obj ZModule => evaluateRational (f.hom (rationalUnit r))) h
  simpa [readTotal] using hv

/-- Rational coefficients retain the negative signed value in column one. -/
theorem rational_vertical_one (r : ℚ) :
    readTotal 1 0 1
      ((((mapBicomplex rationalCoefficients diskBicomplex).total
        (ComplexShape.down ℕ)).d 2 1).hom
        (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
          (ComplexShape.down ℕ) 1 1 2 rfl).hom (rationalUnit r))) = -r := by
  have h := mapped_vertical_coordinate 1 1 2 1 rfl 1 0 (-(𝟙 ZModule))
    original_vertical_one_coordinate
  have hv := congrArg (fun f : rationalCoefficients.obj ZModule ⟶
      rationalCoefficients.obj ZModule => evaluateRational (f.hom (rationalUnit r))) h
  simpa [readTotal, evaluateRational, rationalUnit, TensorProduct.rid_tmul] using hv

example : readTotal 0 0 0
    ((((mapBicomplex rationalCoefficients diskBicomplex).total
      (ComplexShape.down ℕ)).d 1 0).hom
      (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
        (ComplexShape.down ℕ) 0 1 1 rfl).hom (rationalUnit 2))) = 2 :=
  rational_vertical_zero 2

example : readTotal 1 0 1
    ((((mapBicomplex rationalCoefficients diskBicomplex).total
      (ComplexShape.down ℕ)).d 2 1).hom
      (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
        (ComplexShape.down ℕ) 1 1 2 rfl).hom (rationalUnit 2))) = -2 :=
  rational_vertical_one 2

/-- The positive raw input is nonzero independently of any comparison. -/
example : rationalUnit 2 ≠ 0 := by
  intro h
  have hv := congrArg evaluateRational h
  norm_num [evaluateRational] at hv

/-- Multiplication by two is injective on the original integer module. -/
def doubleInt : ZModule ⟶ ZModule := (2 : ℤ) • 𝟙 ZModule

theorem doubleInt_injective : Function.Injective doubleInt.hom := by
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  omega

instance : Mono doubleInt := (ModuleCat.mono_iff_injective _).mpr doubleInt_injective

/-- A literal nonzero input in the modulo-two coefficient object. -/
def modTwoUnit : modTwoCoefficients.obj ZModule :=
  ULift.up ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))

theorem modTwoUnit_ne_zero : modTwoUnit ≠ 0 := by
  intro h
  have hv := congrArg (fun x : modTwoCoefficients.obj ZModule =>
    TensorProduct.rid ℤ (ZMod 2) x.down) h
  have hz : (1 : ZMod 2) = 0 := by
    simpa [modTwoUnit, TensorProduct.rid_tmul] using hv
  exact one_ne_zero hz

/-- The nonexact coefficient functor sends multiplication by two to zero. -/
theorem modTwoCoefficients_map_double : modTwoCoefficients.map doubleInt = 0 := by
  rw [doubleInt, Functor.map_zsmul, Functor.map_id]
  ext x
  cases x with
  | up t =>
    apply ULift.ext
    change (2 : ℤ) • t = 0
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.smul_tmul']
      have hx : (2 : ℤ) • x = 0 := by
        change (2 : ZMod 2) * x = 0
        norm_num
      rw [hx, TensorProduct.zero_tmul]
    | add x y hx hy => simp only [smul_add, hx, hy, zero_add]

/-- Nonexactness is witnessed by failure to preserve a genuine monomorphism. -/
theorem not_mono_modTwoCoefficients_map_double :
    ¬ Mono (modTwoCoefficients.map doubleInt) := by
  intro hm
  have hi := (ModuleCat.mono_iff_injective (modTwoCoefficients.map doubleInt)).mp hm
  have hv : (modTwoCoefficients.map doubleInt).hom modTwoUnit =
      (modTwoCoefficients.map doubleInt).hom 0 := by
    rw [modTwoCoefficients_map_double]
    simp
  exact modTwoUnit_ne_zero (hi hv)

/-- Consequently this coefficient functor cannot preserve homology. -/
theorem modTwoCoefficients_not_preservesHomology :
    ¬ modTwoCoefficients.PreservesHomology := by
  intro h
  letI : modTwoCoefficients.PreservesHomology := h
  letI : PreservesFiniteLimits modTwoCoefficients :=
    Functor.preservesFiniteLimits_of_preservesHomology modTwoCoefficients
  haveI : Mono (modTwoCoefficients.map doubleInt) := inferInstance
  exact not_mono_modTwoCoefficients_map_double inferInstance

/-- The same nonexact functor still earns a finite-stage coefficient isomorphism. -/
example : IsIso (partialTotalCoefficientComparison modTwoCoefficients diskBicomplex 1) :=
  inferInstance

/-- The completed stage isomorphism also requires no preservation of homology. -/
example : IsIso (partialTotalEIntCoefficientComparison modTwoCoefficients
    diskBicomplex ((1 : ℤ) : EInt)) := inferInstance

example : IsIso (partialTotalEIntCoefficientComparison modTwoCoefficients
    diskBicomplex (⊤ : EInt)) := inferInstance

end PartialTotalCoefficientSignsAndNonexact
