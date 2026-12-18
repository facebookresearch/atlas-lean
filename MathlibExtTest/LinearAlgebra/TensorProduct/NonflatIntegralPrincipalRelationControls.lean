/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.RegularPrincipalTensorKernelObstruction
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientHomologyObstruction
public import MathlibExt.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Actual regular integral principal presentation and nonflat tensor homology failure

The original regular integer relation r↦2r is injective. The actual
nonzero class one in Z/2 is killed by two, so the original tensor relation
has a proved nonzero kernel element one tensor1. Native regular-scalar
injectivity on flat modules proves this original coefficient is nonflat.

The original monicity complex has zero native homology, but its actual
tensor image under Z/2 has nonzero native homology. This reuses the published
native coefficient-homology obstruction rather than assuming exact tensoring.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor
open MathlibExt.FiniteRelationCoefficient

namespace MathlibExtTest.NonflatIntegralPrincipalRelationControls

/-- **The actual integer scalar two is regular.**
The original element \(2\in\mathbb Z\) is both left- and right-regular.

**Context.** Native nonzero integer multiplication cancels on both
sides, with no scalar regularity premise on the later coefficient module.

Source: derived here. -/
theorem integer_two_regular : IsRegular (2 : ℤ) :=
  ⟨fun _ _ h => mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h,
    fun _ _ h => mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) h⟩

/-- **The original integer principal relation is injective.**
The actual map \(r\mapsto2r\) on \(\mathbb Z\) is injective.

**Context.** This is the general original principal injectivity
law applied to the proved actual regular integer scalar two.

Source: derived here. -/
theorem integer_principal_injective : Function.Injective (principalRelation (2 : ℤ)) :=
  principalRelation_injective 2 integer_two_regular

/-- **The original Z/2 tensor coefficient is genuinely nonflat.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(\mathbb Z/2)\).

**Context.** The original nonzero class one is killed by the actual
regular integer two, and the general regular-principal nonflatness theorem proves the claim.

Source: derived here. -/
theorem actual_principal_probe_nonflat : ¬ Module.Flat ℤ (ZMod 2) :=
  principalTorsion_not_flat 2 integer_two_regular (1 : ZMod 2) (by decide) one_ne_zero

/-- **The actual principal tensor map has a proved nonzero original kernel tensor.**
The class \(1\otimes1\in(\mathbb Z/2)\otimes_{\mathbb Z}\mathbb Z\)
is nonzero and is killed by the tensor image of multiplication by two.

**Context.** The native tensor right identity detects the actual
class as one, and balanced tensor action retains its original scalar-two annihilation.

Source: derived here. -/
theorem actual_principal_tensor_kernel :
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 ∧
      (principalRelation (2 : ℤ)).lTensor (ZMod 2)
        ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0 :=
  principalTensor_actual_nonzero_kernel 2 (1 : ZMod 2) (by decide) one_ne_zero

/-- **The actual principal tensor map is zero on all original tensors.**
One has \(1_{\mathbb Z/2}\otimes(2\,1_{\mathbb Z})=0\).

**Context.** Native tensor balance moves integer two to every
actual Z/2 first-factor value, where it is zero; no tensor-map outcome is assumed.

Source: derived here. -/
theorem actual_principal_tensor_map_zero :
    (principalRelation (2 : ℤ)).lTensor (ZMod 2) = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro r
  change m ⊗ₜ[ℤ] ((2 : ℤ) * r) = 0
  have hm : (2 : ℤ) • m = 0 := by fin_cases m <;> decide
  rw [← smul_eq_mul,TensorProduct.tmul_smul,← TensorProduct.smul_tmul,hm,
    TensorProduct.zero_tmul]

/-- **The original regular principal monicity complex is explicit.**
The native integer-module complex is \(0\to\mathbb Z\xrightarrow{2}\mathbb Z\).

**Context.** The original regular relation map is retained exactly;
this is a coefficient monicity complex, not a duplicated endomorphism complex.

Source: derived here. -/
def originalComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : (0 : ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ ℤ)
    (ModuleCat.ofHom (principalRelation (2 : ℤ))) zero_comp

/-- **The actual original regular principal map is monic in the native module category.**
The second map of \(0\to\mathbb Z\xrightarrow{2}\mathbb Z\) is monic.

**Context.** Native module-category monicity is earned by the
proved original integral principal injectivity, before tensoring.

Source: derived here. -/
instance originalComplex_mono_g : Mono originalComplex.g :=
  (ModuleCat.mono_iff_injective _).mpr integer_principal_injective

/-- **The actual original tensor middle object is nonzero.**
One has \((\mathbb Z/2)\otimes\mathbb Z\ne0\) as a native module object.

**Context.** Zero of this object would make its identity zero and
kill the proved nonzero original class \(1\otimes1\).

Source: derived here. -/
theorem actual_tensor_middle_not_isZero :
    ¬ IsZero ((tensorLeft (ModuleCat.of ℤ (ZMod 2))).obj originalComplex.X₂) := by
  intro hz
  have h := congrArg (fun f => f ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)))
    (hz.eq_of_src (𝟙 _) 0)
  change ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0 at h
  exact actual_principal_tensor_kernel.1 h

/-- **The original regular principal homology vanishing fails after actual nonflat tensoring.**
One has \(H(0\to\mathbb Z\xrightarrow{2}\mathbb Z)=0\), while
its native tensor image under \(\mathbb Z/2\) has nonzero homology.

**Context.** Original monicity earns original homology zero; the
actual tensor map zero and proved nonzero middle object earn
its failure under the published native criterion.

Source: derived here. -/
theorem actual_principal_homology_vanishing_lost :
    IsZero originalComplex.homology ∧
      ¬ IsZero (originalComplex.map (tensorLeft (ModuleCat.of ℤ (ZMod 2)))).homology := by
  apply MathlibExt.TensorCoefficientQuotient.original_vanishing_tensor_homology_obstruction
    (ModuleCat.of ℤ (ZMod 2)) originalComplex rfl
  · exact congrArg ModuleCat.ofHom actual_principal_tensor_map_zero
  · exact actual_tensor_middle_not_isZero

end MathlibExtTest.NonflatIntegralPrincipalRelationControls
