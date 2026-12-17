/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftOriginalKernelClass

/-!
# Exact coefficient annihilators in the actual original mixed model

For a commutative ring $k$, the actual direct-sum shift mixed model has
an original coefficient class $\widetilde c_a$ in negative-cyclic $H^0$
and a genuine original comparison-kernel element $z_a$. Both are
constructed through the earned completion and original finite-prefix
comparisons, with no class or comparison supplied as input.

The actual coefficient class maps are additive and $k$-linear. Their
zero coefficient criterion is exact, so scalar annihilators are retained:
$rz_a=0$ if and only if $ra=0$. The proof uses the canonical native
homology and kernel inclusions, and the original finite-support
nonvanishing result.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

local notation "K" => directSumShiftWeightComplex k
local notation "ε" => directSumShiftWeightEpsilon k
local notation "hc" => directSumShiftWeightEpsilon_closed k
local notation "hs" => directSumShiftWeightEpsilon_square k
local notation "T" => negativePrefixFunctor K ε 0 hc hs
local notation "c" => negativePrefixCone K ε 0 hc hs

local instance originalMixedKernelScalarHomologyLimit :
    HasLimit (T ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0) :=
  hasLimit_of_sequential_product_and_kernel _

/-- **Original additive coefficient map into completed coordinates.**

The actual completed vectors satisfy $y_{a+b}=y_a+y_b$, because
in every original row the basis vector $(a+b)e_0$ is the sum of the
same original coefficient vectors $ae_0$ and $be_0$.

Source: derived here. -/
theorem directSumShiftCompletedCoefficient_add (a b : k) :
    directSumShiftCompletedCoefficient k (a + b) =
      directSumShiftCompletedCoefficient k a + directSumShiftCompletedCoefficient k b := by
  funext N
  exact Finsupp.single_add _ _ _

/-- **Original ring-scalar action on the completed coefficient vector.**

For $r,a\in k$, the actual completed vector satisfies $y_{ra}=ry_a$
in every original row. This retains the original coefficient multiplication
and basis index.

Source: derived here. -/
theorem directSumShiftCompletedCoefficient_smul (r a : k) :
    directSumShiftCompletedCoefficient k (r • a) = r • directSumShiftCompletedCoefficient k a := by
  funext N
  exact (Finsupp.smul_single _ _ _).symm

/-- **Actual linear coefficient map into the original completion.**

The native linear map $y:k\to W$ sends $a$ to the original completed
vector $y_a=(ae_0)_N$. Its linearity is proved on those same vectors.

Source: derived here. -/
def directSumShiftCompletedCoefficientLinear : k →ₗ[k] directSumShiftCompletedCoordinates k where
  toFun := directSumShiftCompletedCoefficient k
  map_add' := directSumShiftCompletedCoefficient_add k
  map_smul' := directSumShiftCompletedCoefficient_smul k

/-- **Actual linear original negative-cyclic coefficient class map.**

The map $a\mapsto\widetilde c_a$ is the actual completed coefficient
linear map followed by the canonical completion homology class map and
the inverse of the earned original homology comparison.

Source: derived here. -/
def directSumShiftOriginalCoefficientClassLinear :
    k →ₗ[k] (negativeCyclicComplex (directSumShiftGradedMixed k) 0).homology 0 :=
  (directSumShiftOriginalCompletionHomologyIso k).inv.hom.comp
    ((directSumShiftCompletionClassLinear k).comp (directSumShiftCompletedCoefficientLinear k))

/-- **Readout of the actual original linear coefficient class map.**

The actual linear map evaluates at $a$ to the same original
negative-cyclic coefficient class $\widetilde c_a$.

Source: derived here. -/
@[simp]
theorem directSumShiftOriginalCoefficientClassLinear_apply (a : k) :
    directSumShiftOriginalCoefficientClassLinear k a =
      directSumShiftOriginalCoefficientClass k a := rfl

/-- **Exact original coefficient zero criterion in negative-cyclic homology.**

The actual original negative-cyclic coefficient class is zero exactly
when its original coefficient is zero. The forward implication uses
the proved finite-support nonvanishing theorem, and the reverse uses
the canonical zero-class law.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_eq_zero_iff (a : k) :
    directSumShiftOriginalCoefficientClass k a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    exact directSumShiftOriginalCoefficientClass_ne_zero k a ha h
  · rintro rfl
    exact directSumShiftOriginalCoefficientClass_zero k

/-- **Original ring-scalar law on the actual negative-cyclic class.**

For $r,a\in k$, the actual class satisfies $r\widetilde c_a=
\widetilde c_{ra}$. This is the linearity of the earned class map.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_smul (r a : k) :
    r • directSumShiftOriginalCoefficientClass k a =
      directSumShiftOriginalCoefficientClass k (r • a) :=
  (map_smul (directSumShiftOriginalCoefficientClassLinear k) r a).symm

/-- **Exact original coefficient annihilator in negative-cyclic homology.**

The actual class satisfies $r\widetilde c_a=0$ precisely when $ra=0$.
This records the exact coefficient annihilator inside the original native
negative-cyclic homology module.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_smul_eq_zero_iff (r a : k) :
    r • directSumShiftOriginalCoefficientClass k a = 0 ↔ r • a = 0 := by
  rw [directSumShiftOriginalCoefficientClass_smul,
    directSumShiftOriginalCoefficientClass_eq_zero_iff]

/-- **Original ring-scalar law in the genuine native comparison kernel.**

The actual original kernel element satisfies $rz_a=z_{ra}$.
Its canonical kernel inclusion is the same original negative-cyclic
class and is injective, so the scalar law is earned on the original map.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_smul (r a : k) :
    r • directSumShiftOriginalKernelClass k a =
      directSumShiftOriginalKernelClass k (r • a) := by
  apply (ModuleCat.mono_iff_injective
    (kernel.ι (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0))).1
      (by infer_instance)
  rw [map_smul, directSumShiftOriginalKernelClass_ι, directSumShiftOriginalKernelClass_ι,
    directSumShiftOriginalCoefficientClass_smul]

/-- **Exact original coefficient zero criterion in the genuine comparison kernel.**

The actual native kernel element $z_a$ is zero exactly when $a=0$.
Its original inclusion recovers the actual coefficient class, and the
zero coefficient gives the canonical zero kernel element.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_eq_zero_iff (a : k) :
    directSumShiftOriginalKernelClass k a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    exact directSumShiftOriginalKernelClass_ne_zero k a ha h
  · rintro rfl
    exact directSumShiftOriginalKernelClass_zero k

/-- **Exact ring-scalar annihilator in the genuine original comparison kernel.**

The actual element satisfies $rz_a=0$ if and only if $ra=0$ in the
original coefficient ring. Neither a kernel element nor its annihilator
is provided as a construction premise.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_smul_eq_zero_iff (r a : k) :
    r • directSumShiftOriginalKernelClass k a = 0 ↔ r • a = 0 := by
  rw [directSumShiftOriginalKernelClass_smul, directSumShiftOriginalKernelClass_eq_zero_iff]

end CochainComplex.NegativeCyclic
