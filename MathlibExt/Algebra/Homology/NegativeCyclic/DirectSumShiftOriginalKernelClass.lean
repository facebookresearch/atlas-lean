/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftOriginalPrefixComparison
public import MathlibExt.Algebra.Homology.NegativeCyclic.RawKernelExactness

/-!
# Genuine original comparison-kernel class of the non-ML mixed shift

The actual direct-sum shift graded mixed complex has an earned
negative-cyclic completion comparison and earned original finite-prefix
comparisons. Every original finite-prefix $H^0$ is zero, while the
actual completed class of $(ae_0)_N$ is nonzero for $a\ne0$.

Transporting that actual class through the earned native homology
isomorphism gives a nonzero original negative-cyclic $H^0$ class.
The original comparison $g:H^0(\mathsf{NC})\to\lim_NH^0(P_N)$
vanishes because its target is the limit of the actual zero objects.
Thus the transported class gives a genuine element of $\ker g$,
with no expected kernel class or comparison isomorphism as input.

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
local notation "NC" => negativeCyclicComplex (directSumShiftGradedMixed k) 0
local notation "T" => negativePrefixFunctor K ε 0 hc hs
local notation "c" => negativePrefixCone K ε 0 hc hs

local instance directSumShiftOriginalHomologyHasLimit :
    HasLimit (T ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0) :=
  hasLimit_of_sequential_product_and_kernel _

/-- **Earned original completion homology isomorphism.**

The actual native cochain comparison induces the native isomorphism
$H^0(\mathsf{NC})\simeq H^0(C)$, using the original product differential
and the actual term charts already proved.

Source: derived here. -/
def directSumShiftOriginalCompletionHomologyIso :
    NC.homology 0 ≅ (directSumShiftCompletionComplex k).homology 0 :=
  HomologicalComplex.homologyMapIso (directSumShiftOriginalNegativeCyclicCompletionIso k) 0

/-- **Actual original negative-cyclic coefficient class.**

The original class is the inverse homology transport of the actual
completed class $c_a$. Its construction uses the earned comparison of
the same graded mixed product and completed differential.

Source: derived here. -/
def directSumShiftOriginalCoefficientClass (a : k) : NC.homology 0 :=
  (directSumShiftOriginalCompletionHomologyIso k).inv
    (directSumShiftCompletionCoefficientClass k a)

/-- **Nonzero actual original negative-cyclic coefficient class.**

For $a\ne0$, the transported original class is nonzero. Applying the
forward native homology isomorphism recovers the actual nonzero completed
coefficient class.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_ne_zero (a : k) (ha : a ≠ 0) :
    directSumShiftOriginalCoefficientClass k a ≠ 0 := by
  intro h
  apply directSumShiftCompletionCoefficientClass_ne_zero k a ha
  have ht := congrArg (directSumShiftOriginalCompletionHomologyIso k).hom h
  simpa [directSumShiftOriginalCoefficientClass] using ht

/-- **Actual zero target of the original prefix-homology comparison.**

The original inverse limit $\lim_LH^0(P_L)$ is zero, because every
original finite-prefix term has zero native homology, including stage
zero. The proof uses native limit projection extensionality.

Source: derived here. -/
theorem directSumShiftOriginalHomologyLimit_isZero :
    IsZero (limit (T ⋙ HomologicalComplex.homologyFunctor
      (ModuleCat.{u} k) (ComplexShape.up ℤ) 0)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply limit.hom_ext
  intro L
  exact (directSumShiftOriginalPrefix_all_homologyZero k L.unop).eq_of_tgt _ _

/-- **The actual original degree-zero comparison map is zero.**

The original native map from negative-cyclic $H^0$ to the inverse
finite-prefix homology limit is zero because its actual target is zero.
No Mittag--Leffler or derived-limit vanishing is used.

Source: derived here. -/
theorem directSumShiftOriginalComparison_zero :
    HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0 = 0 :=
  (directSumShiftOriginalHomologyLimit_isZero k).eq_of_tgt _ _

/-- **Actual original coefficient-class map into the comparison kernel.**

The original kernel element is the native kernel lift of the actual
transported negative-cyclic coefficient class. Its zero comparison
condition is earned from the actual zero finite-prefix homology limit.

Source: derived here. -/
def directSumShiftOriginalKernelClass (a : k) :
    kernel (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0) :=
  (ModuleCat.kernelIsoKer (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0)).inv
    ⟨directSumShiftOriginalCoefficientClass k a, by
      rw [directSumShiftOriginalComparison_zero]
      rfl⟩

/-- **Original coefficient-class readout of the genuine comparison-kernel element.**

The canonical native kernel inclusion sends the constructed kernel element
back to the same actual original coefficient class.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_ι (a : k) :
    kernel.ι (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0)
      (directSumShiftOriginalKernelClass k a) = directSumShiftOriginalCoefficientClass k a := by
  have h := congrArg (fun f => f
      (⟨directSumShiftOriginalCoefficientClass k a, by
        rw [directSumShiftOriginalComparison_zero]
        rfl⟩ : LinearMap.ker
          (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0).hom))
    (ModuleCat.kernelIsoKer_inv_kernel_ι
      (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0))
  exact h

/-- **Genuine nonzero original comparison-kernel element.**

For $a\ne0$, the actual kernel element is nonzero. Its canonical
inclusion is the proved nonzero original negative-cyclic class, so this
is a genuine kernel element rather than a supplied obstruction witness.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_ne_zero (a : k) (ha : a ≠ 0) :
    directSumShiftOriginalKernelClass k a ≠ 0 := by
  intro h
  apply directSumShiftOriginalCoefficientClass_ne_zero k a ha
  have hi := congrArg
    (kernel.ι (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0)) h
  simpa only [directSumShiftOriginalKernelClass_ι, map_zero] using hi

/-- **Original integer-scalar law on the transported negative-cyclic class.**

For $z\in\mathbb Z$, the actual original class satisfies
$z\widetilde c_a=\widetilde c_{za}$. This follows from native linearity
of the earned homology-isomorphism inverse and the completed scalar law.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_zsmul (z : ℤ) (a : k) :
    z • directSumShiftOriginalCoefficientClass k a =
      directSumShiftOriginalCoefficientClass k (z • a) := by
  unfold directSumShiftOriginalCoefficientClass
  rw [← map_zsmul, directSumShiftCompletionCoefficientClass_zsmul]

/-- **Zero original coefficient gives the zero transported class.**

The actual original negative-cyclic class with coefficient zero is zero,
by the completed zero-class law and the native linear comparison inverse.

Source: derived here. -/
theorem directSumShiftOriginalCoefficientClass_zero :
    directSumShiftOriginalCoefficientClass k 0 = 0 := by
  unfold directSumShiftOriginalCoefficientClass
  rw [directSumShiftCompletionCoefficientClass_zero, map_zero]

/-- **Original integer-scalar law in the genuine comparison kernel.**

For the actual native kernel element $z_a$, integer scalar action satisfies
$rz_a=z_{ra}$. The canonical kernel inclusion reads both sides as the
same original negative-cyclic class, and is injective.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_zsmul (r : ℤ) (a : k) :
    r • directSumShiftOriginalKernelClass k a = directSumShiftOriginalKernelClass k (r • a) := by
  apply (ModuleCat.mono_iff_injective
    (kernel.ι (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0))).1
      (by infer_instance)
  rw [map_zsmul, directSumShiftOriginalKernelClass_ι, directSumShiftOriginalKernelClass_ι,
    directSumShiftOriginalCoefficientClass_zsmul]

/-- **Zero coefficient gives the zero genuine comparison-kernel element.**

The actual kernel element $z_0$ is zero because its native inclusion is
the zero original negative-cyclic class.

Source: derived here. -/
theorem directSumShiftOriginalKernelClass_zero : directSumShiftOriginalKernelClass k 0 = 0 := by
  apply (ModuleCat.mono_iff_injective
    (kernel.ι (HomologicalComplex.sequentialCochainConeHomologyLimitMap T c 0))).1
      (by infer_instance)
  rw [directSumShiftOriginalKernelClass_ι, directSumShiftOriginalCoefficientClass_zero, map_zero]

end CochainComplex.NegativeCyclic
