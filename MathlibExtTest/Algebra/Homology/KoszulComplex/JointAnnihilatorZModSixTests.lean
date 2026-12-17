/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KoszulComplex.TopGeneratorJointKernel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Individual zero divisors and the actual joint top-homology kernel over mod six

Both two and three are nonzero zero divisors in the original ring. Their joint annihilator
is zero, because their difference is one; the native two-generator top homology is therefore
zero. With the single generator two, coefficient three belongs to the actual joint kernel
and gives a defined nonzero native top class. The compatible nonunit generator map four
kills that same class through the canonical determinant action.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory KoszulComplex
open scoped TensorProduct

namespace MathlibExtTest.KoszulComplex.JointAnnihilatorZModSix

private abbrev R := ZMod 6
private abbrev C := ModuleCat.of R R
private abbrev V₂ := Fin 2 →₀ R
private abbrev V₁ := Fin 1 →₀ R
private def basis₂ : Module.Basis (Fin 2) R V₂ := Finsupp.basisSingleOne
private def basis₁ : Module.Basis (Fin 1) R V₁ := Finsupp.basisSingleOne
private def pairFunctional : V₂ →ₗ[R] R :=
  Finsupp.linearCombination R (fun i : Fin 2 => Fin.cases 2 (fun _ => 3) i)
private def singleFunctional : V₁ →ₗ[R] R := Finsupp.linearCombination R (fun _ => 2)
private abbrev pairKernel := generatorJointKernel R C 2 basis₂ pairFunctional
private abbrev singleKernel := generatorJointKernel R C 1 basis₁ singleFunctional
private abbrev pairEquiv :=
  topHomologyJointKernelEquiv.{0, 0, 0, 0, 0} R C 2 basis₂ pairFunctional
private abbrev singleEquiv :=
  topHomologyJointKernelEquiv.{0, 0, 0, 0, 0} R C 1 basis₁ singleFunctional
private abbrev pairComplex :=
  (((ModuleCat.tensorBifunctorAt.{0, 0, 0} R).obj C).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj
      (((ModuleCat.uliftFunctor.{0, 0} R).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (complex R V₂ pairFunctional))

private theorem pairKernel_zero (r : pairKernel) : r.val = 0 := by
  have h := (mem_generatorJointKernel_iff R C 2 basis₂ pairFunctional r.val).mp r.property
  have h2 : (2 : R) • r.val = 0 := by
    simpa [pairFunctional, basis₂, Finsupp.coe_basisSingleOne,
      Finsupp.linearCombination_single] using h 0
  have h3 : (3 : R) • r.val = 0 := by
    simpa [pairFunctional, basis₂, Finsupp.coe_basisSingleOne,
      Finsupp.linearCombination_single] using h 1
  calc
    r.val = ((3 : R) - 2) • r.val := by norm_num
    _ = (3 : R) • r.val - (2 : R) • r.val := sub_smul _ _ _
    _ = 0 := by rw [h3, h2, sub_self]

private def originalThree : singleKernel :=
  ⟨3, (mem_generatorJointKernel_iff R C 1 basis₁ singleFunctional 3).mpr (by
    intro i
    fin_cases i
    norm_num [singleFunctional, basis₁, Finsupp.coe_basisSingleOne,
      Finsupp.linearCombination_single, smul_eq_mul])⟩
private def originalClass := singleEquiv.symm originalThree

/-- Two and three are both nonzero in the actual coefficient ring. -/
theorem generators_nonzero : (2 : R) ≠ 0 ∧ (3 : R) ≠ 0 := by decide

/-- Each generator is a zero divisor with the other original nonzero generator as witness. -/
theorem individual_zero_divisor_witness : (2 : R) * (3 : R) = 0 := by decide

/-- The actual joint annihilator of the two generators is zero. -/
theorem pair_joint_kernel_eq_bot : pairKernel = ⊥ := by
  apply bot_unique
  intro r hr
  exact Submodule.mem_bot.mpr (pairKernel_zero ⟨r, hr⟩)

/-- Every actual native two-generator top homology class is zero. -/
theorem pair_native_top_class_zero (z : pairComplex.homology 2) : z = 0 := by
  apply pairEquiv.injective
  rw [map_zero]
  apply Subtype.ext
  change (pairEquiv z).val = 0
  exact pairKernel_zero _

/-- The original scalar three belongs to the single-generator actual joint kernel. -/
theorem original_three_joint_kernel : (3 : R) ∈ singleKernel := originalThree.property

/-- The inverse canonical presentation defines a native class with original coefficient three. -/
theorem original_class_read :
    tensorTopHomologyReader.{0, 0, 0, 0, 0} R C 1 basis₁ singleFunctional originalClass = 3 :=
  topHomologyJointKernelEquiv_symm_val R C 1 basis₁ singleFunctional originalThree

/-- The original single-generator native class is nonzero. -/
theorem original_class_ne_zero : originalClass ≠ 0 := by
  intro h
  have hz := congrArg
    (tensorTopHomologyReader.{0, 0, 0, 0, 0} R C 1 basis₁ singleFunctional) h
  rw [original_class_read, map_zero] at hz
  exact (by decide : (3 : R) ≠ 0) hz

private def fourGenerator : Module.End R V₁ :=
  Finsupp.linearCombination R (fun _ => Finsupp.single 0 4)
private theorem fourGenerator_functional :
    singleFunctional.comp fourGenerator = singleFunctional := by
  apply Finsupp.lhom_ext
  intro i r
  fin_cases i
  simp [LinearMap.comp_apply, singleFunctional, fourGenerator,
    Finsupp.linearCombination_single, map_smul, smul_eq_mul, mul_assoc] <;> norm_num

private theorem fourGenerator_det :
    (LinearMap.toMatrix basis₁ basis₁ fourGenerator).det = 4 := by
  rw [Matrix.det_fin_one]
  simp [LinearMap.toMatrix_apply, basis₁, Finsupp.coe_basisSingleOne,
    fourGenerator, Finsupp.linearCombination_single, Finsupp.single_apply, smul_eq_mul]

private def fourAction := liftedGeneratorTensorHomologyMap.{0, 0, 0, 0, 0}
  R C singleFunctional singleFunctional fourGenerator fourGenerator_functional 1

/-- The actual nonunit scalar-generator map preserves the original generator functional. -/
theorem actual_four_compatible : singleFunctional.comp fourGenerator = singleFunctional :=
  fourGenerator_functional

/-- The determinant of the actual one-generator matrix is four. -/
theorem actual_four_determinant :
    (LinearMap.toMatrix basis₁ basis₁ fourGenerator).det = 4 := fourGenerator_det

/-- The actual canonical joint-kernel map kills the original nonzero kernel element. -/
theorem four_kernel_kills_original :
    jointKernelGeneratorMap.{0, 0, 0, 0, 0} R C 1 basis₁ basis₁
      singleFunctional singleFunctional fourGenerator fourGenerator_functional
        originalThree = 0 := by
  apply Subtype.ext
  rw [jointKernelGeneratorMap_val, fourGenerator_det]
  change (4 : R) • (3 : R) = 0
  norm_num [smul_eq_mul]

/-- The actual native generator homology map kills the same defined nonzero class. -/
theorem four_homology_kills_original : fourAction.hom originalClass = 0 := by
  apply singleEquiv.injective
  rw [map_zero]
  change singleEquiv ((liftedGeneratorTensorHomologyMap R C singleFunctional singleFunctional
    fourGenerator fourGenerator_functional 1).hom originalClass) = 0
  rw [topHomologyJointKernelEquiv_generator]
  change jointKernelGeneratorMap R C 1 basis₁ basis₁ singleFunctional singleFunctional
    fourGenerator fourGenerator_functional
      (singleEquiv (singleEquiv.symm originalThree)) = 0
  rw [LinearEquiv.apply_symm_apply, four_kernel_kills_original]

/-- Native scalar two annihilates the same actual single-generator top class. -/
theorem twice_original_class : (2 : R) • originalClass = 0 := by
  apply tensorTopHomologyReader_injective R C 1 basis₁ singleFunctional
  simpa only [map_smul, original_class_read, map_zero] using
    (show (2 : R) • (3 : R) = 0 by norm_num [smul_eq_mul])

end MathlibExtTest.KoszulComplex.JointAnnihilatorZModSix
