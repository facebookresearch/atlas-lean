/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.RelationPresentationCoefficientMaps
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Original regular principal relations can acquire nonzero tensor kernels

A regular element a gives the original injective principal relation
R→R, r↦a*r. An actual nonzero module element m killed by a gives a
nonzero original tensor element m tensor1 killed by the tensor relation.
Native tensor right identity detects that value. Such a module is
nonflat, by the actual regular-scalar injectivity law on flat modules.

No regular scalar action on the coefficient module is assumed; the
original torsion value is the obstruction. All ring/module universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]

/-- **The original principal relation is the actual scalar End on R.**
For \(a\in R\), the native relation map is \(r\mapsto ar\).

**Context.** This is native LinearMap.lsmul on the original regular
module, without a new principal quotient or resolution factory.

Source: derived here. -/
abbrev principalRelation (a : R) : Module.End R R := LinearMap.lsmul R R a

/-- **An original regular element gives an injective actual principal relation.**
If \(a\) is regular, then \(r\mapsto ar\) is injective on \(R\).

**Context.** Original left regularity is precisely injectivity of the
actual left-multiplication map, with no module scalar-regularity premise.

Source: derived here. -/
theorem principalRelation_injective (a : R) (ha : IsRegular a) :
    Function.Injective (principalRelation a) := ha.left

/-- **The actual principal tensor map retains the original torsion value.**
One has \((1_M\otimes a)(m\otimes1)=a\,(m\otimes1)\).

**Context.** The original coefficient map sends one to \(a\), and
native balanced tensor relations retain the same scalar on the first factor.

Source: derived here. -/
theorem principalRelation_tensor_one (a : R) (m : M) :
    (principalRelation a).lTensor M (m ⊗ₜ[R] (1 : R)) =
      a • (m ⊗ₜ[R] (1 : R)) := by
  change m ⊗ₜ[R] (a • (1 : R)) = a • (m ⊗ₜ[R] (1 : R))
  rw [TensorProduct.tmul_smul]

/-- **An actual nonzero torsion coefficient gives a nonzero tensor kernel element.**
If \(m\ne0\) and \(am=0\), then \(m\otimes1\ne0\)
and \((1_M\otimes a)(m\otimes1)=0\).

**Context.** Native tensor right identity detects \(m\otimes1\) as
the original \(m\); balanced tensor scalar transport proves the actual kernel equation.

Source: derived here. -/
theorem principalTensor_actual_nonzero_kernel (a : R) (m : M) (hm : a • m = 0) (hne : m ≠ 0) :
    (m ⊗ₜ[R] (1 : R) : M ⊗[R] R) ≠ 0 ∧
      (principalRelation a).lTensor M (m ⊗ₜ[R] (1 : R)) = 0 := by
  constructor
  · intro hz
    have h := congrArg (TensorProduct.rid R M) hz
    exact hne (by simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using h)
  · rw [principalRelation_tensor_one, ← TensorProduct.smul_tmul, hm, TensorProduct.zero_tmul]

/-- **Original regularity and actual coefficient torsion prove nonflatness.**
If \(a\) is regular, \(am=0\) and \(m\ne0\), then \(M\) is not flat over \(R\).

**Context.** Native flatness makes the actual regular-scalar map
injective. Its equality between \(m\) and zero contradicts the proved original nonzero value.

Source: derived here. -/
theorem principalTorsion_not_flat (a : R) (ha : IsRegular a) (m : M)
    (hm : a • m = 0) (hne : m ≠ 0) : ¬ Module.Flat R M := by
  intro hflat
  letI : Module.Flat R M := hflat
  have hinj : Function.Injective (fun x : M => a • x) :=
    Module.Flat.isSMulRegular_of_isRegular (M := M) ha
  apply hne
  apply hinj
  rw [hm, smul_zero]

/-- **A regular principal relation can lose actual tensor injectivity.**
If \(am=0\), \(m\ne0\), then the original tensor map \(1_M\otimes a\) is not injective.

**Context.** The actual nonzero kernel tensor is explicitly proved;
its value agrees with the original zero tensor value, without an assumed failure of exactness.

Source: derived here. -/
theorem principalTensor_not_injective (a : R) (m : M) (hm : a • m = 0) (hne : m ≠ 0) :
    ¬ Function.Injective ((principalRelation a).lTensor M) := by
  intro hinj
  have h := principalTensor_actual_nonzero_kernel a m hm hne
  exact h.1 (hinj (h.2.trans ((principalRelation a).lTensor M).map_zero.symm))

end MathlibExt.FiniteRelationCoefficient
