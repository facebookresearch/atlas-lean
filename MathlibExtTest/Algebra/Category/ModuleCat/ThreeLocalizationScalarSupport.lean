/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationScalarDefects
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactCoefficientDefectSupport

/-!
# Complete scalar defect support

For localization $G:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Mod}_{S^{-1}\mathbb Z}$
at $S=\{3^k:k\ge0\}$, put $τ_j=j1_G$, $j=2,3$.
Both derived scalar-two defect supports are exactly $\{0\}$, with explicit
nonzero witnesses at $T=\mathbb Z/2\mathbb Z$. Both scalar-three supports
are empty. Scalar-two exact dimension is only zero; scalar three has none.

**Hypotheses.** The actual exact integer-module localization functor.

**Source.** Exact coefficient profiles and surviving degree-zero defect maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.ThreeLocalizationDerivedCoefficients (S A C G)
open MathlibExtTest.ThreeLocalizationSurvivingDerivedCoefficients (torsionTwo)
open MathlibExtTest.ThreeLocalizationScalarDefects
  (τ₂ τ₃ scalar_two_torsion_component_zero
    scalar_two_kernel_torsion_not_isZero scalar_two_cokernel_torsion_not_isZero
    scalar_three_kernel_support_empty scalar_three_cokernel_support_empty)

namespace MathlibExtTest.ThreeLocalizationScalarSupport

/-- **Original kernel witness.** $(\ker τ_2)(T)\cong G(T)$.

**Hypotheses.** $G$ is localization at powers of three, $τ_2=2\,1_G$,
$T=\mathbb Z/2\mathbb Z$.

**Source.** Kernel evaluation and the zero endomorphism on nonzero $G(T)$.

Source: derived here. -/
def scalar_two_kernel_torsion_iso :
    (kernel τ₂).obj torsionTwo ≅ G.obj torsionTwo :=
  PreservesKernel.iso ((evaluation C (ModuleCat.{0} A)).obj torsionTwo) τ₂ ≪≫
    kernelIsoOfEq scalar_two_torsion_component_zero ≪≫
      kernelZeroIsoSource (X := G.obj torsionTwo) (Y := G.obj torsionTwo)

/-- **Original cokernel witness.** $(\operatorname{coker}τ_2)(T)\cong G(T)$.

**Hypotheses.** $G$ is localization at powers of three, $τ_2=2\,1_G$,
$T=\mathbb Z/2\mathbb Z$.

**Source.** Cokernel evaluation and the zero endomorphism on nonzero $G(T)$.

Source: derived here. -/
def scalar_two_cokernel_torsion_iso :
    (cokernel τ₂).obj torsionTwo ≅ G.obj torsionTwo :=
  PreservesCokernel.iso ((evaluation C (ModuleCat.{0} A)).obj torsionTwo) τ₂ ≪≫
    cokernelIsoOfEq scalar_two_torsion_component_zero ≪≫
      cokernelZeroIsoTarget (X := G.obj torsionTwo) (Y := G.obj torsionTwo)

/-- **Derived kernel witness.** $(\ker\mathrm R^0τ_2)(T)\cong G(T)$.

**Hypotheses.** Exact localization $G$ at three, $τ_2=2\,1_G$,
$T=\mathbb Z/2\mathbb Z$.

**Source.** The degree-zero kernel comparison and original witness.

Source: derived here. -/
def scalar_two_rightDerived_zero_kernel_iso :
    (kernel (NatTrans.rightDerived τ₂ 0)).obj torsionTwo ≅ G.obj torsionTwo :=
  (NatTrans.rightDerivedZeroKernelIso τ₂).app torsionTwo ≪≫
    scalar_two_kernel_torsion_iso

/-- **Derived cokernel witness.** $(\operatorname{coker}\mathrm R^0τ_2)(T)\cong G(T)$.

**Hypotheses.** Exact localization $G$ at three, $τ_2=2\,1_G$,
$T=\mathbb Z/2\mathbb Z$.

**Source.** The degree-zero cokernel comparison and original witness.

Source: derived here. -/
def scalar_two_rightDerived_zero_cokernel_iso :
    (cokernel (NatTrans.rightDerived τ₂ 0)).obj torsionTwo ≅ G.obj torsionTwo :=
  (NatTrans.rightDerivedZeroCokernelIso τ₂).app torsionTwo ≪≫
    scalar_two_cokernel_torsion_iso

/-- **Kernel support is exactly zero.**
$\operatorname{supp}(n\mapsto\ker\mathrm R^nτ_2)=\{0\}$.

**Hypotheses.** $τ_2=2\,1_G$ for the exact localization at powers of three.

**Source.** Positive vanishing and the nonzero original defect at $T$.

Source: derived here. -/
theorem scalar_two_kernel_support_singleton :
    FunctorFamily.support (fun n => kernel (NatTrans.rightDerived τ₂ n)) = {0} := by
  rw [NatTrans.rightDerived_kernel_support_eq_boundary τ₂]
  ext n
  constructor
  · intro h
    simpa only [Set.mem_singleton_iff] using h.1
  · intro h
    have hn : n = 0 := by simpa only [Set.mem_singleton_iff] using h
    exact ⟨hn, ⟨torsionTwo, scalar_two_kernel_torsion_not_isZero⟩⟩

/-- **Cokernel support is exactly zero.**
$\operatorname{supp}(n\mapsto\operatorname{coker}\mathrm R^nτ_2)=\{0\}$.

**Hypotheses.** $τ_2=2\,1_G$ for the exact localization at powers of three.

**Source.** Positive vanishing and the nonzero original defect at $T$.

Source: derived here. -/
theorem scalar_two_cokernel_support_singleton :
    FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived τ₂ n)) = {0} := by
  rw [NatTrans.rightDerived_cokernel_support_eq_boundary τ₂]
  ext n
  constructor
  · intro h
    simpa only [Set.mem_singleton_iff] using h.1
  · intro h
    have hn : n = 0 := by simpa only [Set.mem_singleton_iff] using h
    exact ⟨hn, ⟨torsionTwo, scalar_two_cokernel_torsion_not_isZero⟩⟩

/-- **Exact kernel dimension.** For $d\ge0$, the derived scalar-two kernel
family has exact dimension $d$ iff $d=0$.

**Hypotheses.** $τ_2=2\,1_G$ for the exact localization at powers of three.

**Source.** The complete profile and nonzero boundary witness.

Source: derived here. -/
theorem scalar_two_kernel_hasDimension_iff (d : ℕ) :
    FunctorFamily.HasDimension (fun n => kernel (NatTrans.rightDerived τ₂ n)) d ↔
      d = 0 := by
  rw [NatTrans.rightDerived_kernel_hasDimension_iff τ₂ d]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, ⟨torsionTwo, scalar_two_kernel_torsion_not_isZero⟩⟩

/-- **Exact cokernel dimension.** For $d\ge0$, the derived scalar-two
cokernel family has exact dimension $d$ iff $d=0$.

**Hypotheses.** $τ_2=2\,1_G$ for the exact localization at powers of three.

**Source.** The complete profile and nonzero boundary witness.

Source: derived here. -/
theorem scalar_two_cokernel_hasDimension_iff (d : ℕ) :
    FunctorFamily.HasDimension (fun n => cokernel (NatTrans.rightDerived τ₂ n)) d ↔
      d = 0 := by
  rw [NatTrans.rightDerived_cokernel_hasDimension_iff τ₂ d]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, ⟨torsionTwo, scalar_two_cokernel_torsion_not_isZero⟩⟩

/-- **No exact scalar-three kernel dimension.** The derived kernel family of
$τ_3=3\,1_G$ has no exact dimension $d\ge0$.

**Hypotheses.** Localization at powers of three.

**Source.** Empty support has no nonzero boundary witness.

Source: derived here. -/
theorem scalar_three_kernel_not_hasDimension (d : ℕ) :
    ¬ FunctorFamily.HasDimension (fun n => kernel (NatTrans.rightDerived τ₃ n)) d := by
  intro h
  have hd := h.2
  rw [scalar_three_kernel_support_empty] at hd
  exact hd

/-- **No exact scalar-three cokernel dimension.** The derived cokernel family
of $τ_3=3\,1_G$ has no exact dimension $d\ge0$.

**Hypotheses.** Localization at powers of three.

**Source.** Empty support has no nonzero boundary witness.

Source: derived here. -/
theorem scalar_three_cokernel_not_hasDimension (d : ℕ) :
    ¬ FunctorFamily.HasDimension (fun n => cokernel (NatTrans.rightDerived τ₃ n)) d := by
  intro h
  have hd := h.2
  rw [scalar_three_cokernel_support_empty] at hd
  exact hd

/-- **Complete scalar support comparison.** For $τ_j=j1_G$, $j=2,3$,
both derived scalar-two defect supports are $\{0\}$ and both scalar-three
supports are empty.

**Hypotheses.** The actual exact integer-module localization at three.

**Source.** The surviving degree-zero witnesses and scalar-three invertibility.

Source: derived here. -/
theorem scalar_two_three_complete_defect_support :
    FunctorFamily.support (fun n => kernel (NatTrans.rightDerived τ₂ n)) = {0} ∧
      FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived τ₂ n)) = {0} ∧
      FunctorFamily.support (fun n => kernel (NatTrans.rightDerived τ₃ n)) = ∅ ∧
      FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived τ₃ n)) = ∅ := by
  exact ⟨scalar_two_kernel_support_singleton, scalar_two_cokernel_support_singleton,
    scalar_three_kernel_support_empty, scalar_three_cokernel_support_empty⟩

end MathlibExtTest.ThreeLocalizationScalarSupport
