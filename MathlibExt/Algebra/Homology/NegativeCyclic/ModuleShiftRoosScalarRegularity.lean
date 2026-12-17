/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftRoosAnnihilator
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Scalar regularity detected by the actual shift Roos coefficient image

Let $R$ be a ring and $M$ an $R$-module. The original inverse tower
has term $\bigoplus_{i\ge0}M$ and successor bond the direct-sum shift.
Its native Roos cokernel contains the actual injective coefficient map
$m\mapsto r_m$, built from the constant original input $(me_0)_N$.

The image of that actual map is canonically linearly equivalent to $M$.
A scalar is regular on this coefficient image exactly when it is regular
on $M$. Regularity on the full native Roos cokernel therefore implies
regularity on $M$; the converse for the full cokernel is not claimed.
An actual nonzero coefficient killed by a scalar gives an explicit
nonzero class witnessing failure of full cokernel regularity.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.NegativeCyclic

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

local notation "T" => moduleDirectSumShiftTower R M
local notation "L" => sequentialLimOne T
local notation "r" => moduleDirectSumShiftRoosLinear R M

/-- **Actual coefficient image in the original native Roos cokernel.**

The coefficient image is the native submodule $\operatorname{im}r$ of
$\operatorname{coker}D$, using the actual injective class map $r$.
It imposes no chosen submodule or image-comparison hypothesis.

Source: derived here. -/
abbrev moduleShiftRoosCoefficientImage : Submodule R L := LinearMap.range r

/-- **Canonical actual coefficient-image linear equivalence.**

The original coefficient map identifies $M$ with its actual image in
$\operatorname{coker}D$. Injectivity is the finite-support obstruction,
and surjectivity onto the range is the native range-restriction theorem.

Source: derived here. -/
def moduleShiftRoosCoefficientImageEquiv :
    M ≃ₗ[R] moduleShiftRoosCoefficientImage R M :=
  LinearEquiv.ofBijective r.rangeRestrict
    ⟨(LinearMap.injective_rangeRestrict_iff r).2 (moduleDirectSumShiftRoosLinear_injective R M),
      LinearMap.surjective_rangeRestrict r⟩

/-- **Original scalar readout of the actual image equivalence.**

The native image equivalence is $R$-linear, so $e(am)=ae(m)$ on the
same original coefficient image, for every scalar $a\in R$.

Source: derived here. -/
theorem moduleShiftRoosCoefficientImageEquiv_smul (a : R) (m : M) :
    moduleShiftRoosCoefficientImageEquiv R M (a • m) =
      a • moduleShiftRoosCoefficientImageEquiv R M m :=
  map_smul (moduleShiftRoosCoefficientImageEquiv R M) a m

/-- **Exact scalar regularity on the actual coefficient image.**

A scalar $a$ acts injectively on $\operatorname{im}r$ exactly when it
acts injectively on the original module $M$. Both directions use the
actual native linear equivalence of the original coefficient image.

Source: derived here. -/
theorem moduleShiftRoosCoefficientImage_isSMulRegular_iff (a : R) :
    IsSMulRegular (moduleShiftRoosCoefficientImage R M) a ↔ IsSMulRegular M a := by
  constructor
  · intro ha m n h
    apply (moduleShiftRoosCoefficientImageEquiv R M).injective
    apply ha
    rw [← map_smul, ← map_smul, h]
  · intro ha x y h
    apply (moduleShiftRoosCoefficientImageEquiv R M).symm.injective
    apply ha
    rw [← map_smul, ← map_smul, h]

/-- **Full native Roos scalar regularity requires original module regularity.**

If multiplication by $a$ is injective on the actual native Roos cokernel,
then it is injective on the original coefficient module. The proof uses
the actual injective class map and its original scalar law.

Source: derived here. -/
theorem moduleShiftRoos_isSMulRegular_of_full (a : R) (ha : IsSMulRegular L a) :
    IsSMulRegular M a := by
  intro m n h
  apply moduleDirectSumShiftRoosLinear_injective R M
  apply ha
  rw [← map_smul, ← map_smul, h]

/-- **A nonregular original scalar is nonregular on the full native Roos cokernel.**

If scalar action on $M$ fails to be injective, it also fails on the
actual native shift Roos cokernel. This is the contrapositive of the
proved original coefficient-map implication.

Source: derived here. -/
theorem moduleShiftRoos_not_isSMulRegular_of_module (a : R) (ha : ¬ IsSMulRegular M a) :
    ¬ IsSMulRegular L a := by
  intro h
  exact ha (moduleShiftRoos_isSMulRegular_of_full R M a h)

/-- **Explicit nonzero native Roos class killed by an original scalar.**

For an actual coefficient $m\ne0$ with $am=0$, the native class
$r_m$ is nonzero and satisfies $ar_m=0$. Both facts are earned from the
original coefficient map and exact annihilator criterion.

Source: derived here. -/
theorem moduleShiftRoos_nonzero_annihilated_class (a : R) (m : M)
    (hm : m ≠ 0) (ham : a • m = 0) :
    moduleDirectSumShiftRoosClass R M m ≠ 0 ∧
      a • moduleDirectSumShiftRoosClass R M m = 0 :=
  ⟨moduleDirectSumShiftRoosClass_ne_zero R M m hm,
    (moduleDirectSumShiftRoosClass_smul_eq_zero_iff R M a m).2 ham⟩

/-- **Actual annihilated coefficient witnesses full scalar nonregularity.**

For $m\ne0$ and $am=0$, scalar $a$ is not regular on the actual
native shift Roos cokernel. The explicit nonzero class $r_m$ has the
same scalar image as zero.

Source: derived here. -/
theorem moduleShiftRoos_not_isSMulRegular_of_annihilator (a : R) (m : M)
    (hm : m ≠ 0) (ham : a • m = 0) : ¬ IsSMulRegular L a := by
  intro h
  apply moduleDirectSumShiftRoosClass_ne_zero R M m hm
  exact h ((moduleDirectSumShiftRoosClass_smul_eq_zero_iff R M a m).2 ham |>.trans
    (smul_zero a).symm)

end CochainComplex.NegativeCyclic
