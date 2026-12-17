/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationSurvivingDerivedCoefficients
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientZeroDefects
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Scalar defects at localization of three

Set $C=\mathrm{Mod}_{\mathbb Z}$, $S=\{3^k:k\ge0\}$, $A=S^{-1}\mathbb Z$,
and let $G:C\to\mathrm{Mod}_A$ be localization. Both families $τ_j=j1_G$,
$j=2,3$, are nonzero. On surviving $T=\mathbb Z/2\mathbb Z$, scalar two is
zero and scalar three invertible. The degree-zero scalar-two map has nonzero
kernel/cokernel and is neither monic nor epic. Scalar three has no derived
kernel/cokernel support in any degree.

**Hypotheses.** The actual additive exact integer-module localization functor.

**Source.** The annihilator criterion, scalar units, degree-zero comparison,
and kernel/cokernel universal properties.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.ThreeLocalizationDerivedCoefficients (S A C G)
open MathlibExtTest.ThreeLocalizationSurvivingDerivedCoefficients
  (torsionTwo α₂ torsionTwo_scalar_two_zero localized_torsionTwo_not_isZero)

namespace MathlibExtTest.ThreeLocalizationScalarDefects

/-- **Target scalar two.** Set $τ_2=2\,1_G$ for localization
$G:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Mod}_{S^{-1}\mathbb Z}$ at powers of three.

**Hypotheses.** The fixed additive localization functor.

**Source.** Scalar multiplication of natural transformations.

Source: derived here. -/
abbrev τ₂ : G ⟶ G := (2 : ℕ) • 𝟙 G

/-- **Target scalar three.** Set $τ_3=3\,1_G$ for localization
$G:\mathrm{Mod}_{\mathbb Z}\to\mathrm{Mod}_{S^{-1}\mathbb Z}$ at powers of three.

**Hypotheses.** The fixed additive localization functor.

**Source.** Scalar multiplication of natural transformations.

Source: derived here. -/
abbrev τ₃ : G ⟶ G := (3 : ℕ) • 𝟙 G

private theorem localized_free_two_ne_zero :
    (ModuleCat.of ℤ ℤ).localizedModuleMkLinearMap S (2 : ℤ) ≠ 0 := by
  intro h
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff S
      ((ModuleCat.of ℤ ℤ).localizedModuleMkLinearMap S)).mp h
  change (s : ℤ) • (2 : ℤ) = 0 at hs
  rw [zsmul_eq_mul] at hs
  change (s : ℤ) * (2 : ℤ) = 0 at hs
  obtain ⟨k, hk⟩ := s.property
  rw [← hk] at hs
  exact (mul_ne_zero (pow_ne_zero k (by decide : (3 : ℤ) ≠ 0))
    (by decide : (2 : ℤ) ≠ 0)) hs

/-- **Nonzero target scalar two.** For $τ_2=2\,1_G$, one has $τ_2\ne0$.

**Hypotheses.** Localization $G$ of integer modules at powers of three.

**Source.** No denominator annihilates two in the localized free module.

Source: derived here. -/
theorem scalar_two_target_ne_zero : τ₂ ≠ 0 := by
  intro h
  let M : C := ModuleCat.of ℤ ℤ
  let f := M.localizedModuleMkLinearMap S
  have hh := congrArg (fun η : G ⟶ G => (η.app M).hom (f (1 : ℤ))) h
  change (2 : ℕ) • f (1 : ℤ) = 0 at hh
  have hmap : f (2 : ℤ) = (2 : ℕ) • f (1 : ℤ) := by
    rw [two_nsmul]
    change f ((1 : ℤ) + 1) = f (1 : ℤ) + f (1 : ℤ)
    exact f.map_add _ _
  exact localized_free_two_ne_zero (hmap.trans hh)

/-- **Zero scalar-two component.** For $T=\mathbb Z/2\mathbb Z$,
$(τ_2)_T=0$.

**Hypotheses.** $τ_2=2\,1_G$ for the actual localization at three.

**Source.** Additivity of $G$ and scalar two vanishing on $T$.

Source: derived here. -/
theorem scalar_two_torsion_component_zero : τ₂.app torsionTwo = 0 := by
  have h : G.map ((2 : ℕ) • 𝟙 torsionTwo) = 0 := by
    change G.map (α₂.app torsionTwo) = 0
    rw [torsionTwo_scalar_two_zero, CategoryTheory.Functor.map_zero]
  rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at h
  exact h

/-- **The component is not monic.** $(τ_2)_T$ is not monic.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and localization at three.

**Source.** A monic zero endomorphism forces its nonzero source to be zero.

Source: derived here. -/
theorem scalar_two_torsion_component_not_mono : ¬ Mono (τ₂.app torsionTwo) := by
  intro h
  letI := h
  exact localized_torsionTwo_not_isZero
    (IsZero.of_mono_eq_zero (τ₂.app torsionTwo) scalar_two_torsion_component_zero)

/-- **The component is not epic.** $(τ_2)_T$ is not epic.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and localization at three.

**Source.** An epic zero endomorphism forces its nonzero target to be zero.

Source: derived here. -/
theorem scalar_two_torsion_component_not_epi : ¬ Epi (τ₂.app torsionTwo) := by
  intro h
  letI := h
  exact localized_torsionTwo_not_isZero
    (IsZero.of_epi_eq_zero (τ₂.app torsionTwo) scalar_two_torsion_component_zero)

/-- **Nonzero original kernel.** $(\ker τ_2)(T)\ne0$.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and localization at three.

**Source.** The evaluated kernel of the zero component on nonzero $G(T)$.

Source: derived here. -/
theorem scalar_two_kernel_torsion_not_isZero :
    ¬ IsZero ((kernel τ₂).obj torsionTwo) := by
  let ev := (evaluation C (ModuleCat.{0} A)).obj torsionTwo
  let e : (kernel τ₂).obj torsionTwo ≅ G.obj torsionTwo :=
    PreservesKernel.iso ev τ₂ ≪≫
      kernelIsoOfEq scalar_two_torsion_component_zero ≪≫
        kernelZeroIsoSource (X := G.obj torsionTwo) (Y := G.obj torsionTwo)
  intro h
  exact localized_torsionTwo_not_isZero (e.isZero_iff.mp h)

/-- **Nonzero original cokernel.** $(\operatorname{coker}τ_2)(T)\ne0$.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and localization at three.

**Source.** The evaluated cokernel of the zero component on nonzero $G(T)$.

Source: derived here. -/
theorem scalar_two_cokernel_torsion_not_isZero :
    ¬ IsZero ((cokernel τ₂).obj torsionTwo) := by
  let ev := (evaluation C (ModuleCat.{0} A)).obj torsionTwo
  let e : (cokernel τ₂).obj torsionTwo ≅ G.obj torsionTwo :=
    PreservesCokernel.iso ev τ₂ ≪≫
      cokernelIsoOfEq scalar_two_torsion_component_zero ≪≫
        cokernelZeroIsoTarget (X := G.obj torsionTwo) (Y := G.obj torsionTwo)
  intro h
  exact localized_torsionTwo_not_isZero (e.isZero_iff.mp h)

/-- **Invertible target scalar three.** $τ_3=3\,1_G$ is an isomorphism.

**Hypotheses.** Localization $G$ of integer modules at powers of three.

**Source.** Three is a unit in the localized ring.

Source: derived here. -/
theorem scalar_three_target_isIso : IsIso τ₃ := by
  letI (M : C) : IsIso (τ₃.app M) :=
    ThreeLocalizationDerivedCoefficients.scalar_three_isIso (G.obj M)
  exact NatIso.isIso_of_isIso_app τ₃

/-- **Nonzero target scalar three.** $τ_3=3\,1_G$ is nonzero.

**Hypotheses.** Localization at three and surviving $T=\mathbb Z/2\mathbb Z$.

**Source.** An invertible zero endomorphism cannot act on nonzero $G(T)$.

Source: derived here. -/
theorem scalar_three_target_ne_zero : τ₃ ≠ 0 := by
  intro h
  letI := scalar_three_target_isIso
  have hz : τ₃.app torsionTwo = 0 := congrArg (fun η : G ⟶ G => η.app torsionTwo) h
  exact localized_torsionTwo_not_isZero
    (IsZero.of_epi_eq_zero (τ₃.app torsionTwo) hz)

/-- **Derived scalar three is invertible.** $\mathrm R^nτ_3$ is an isomorphism
for every $n\ge0$.

**Hypotheses.** $τ_3=3\,1_G$ for localization of integer modules at three.

**Source.** Right derivation preserves the scalar-three natural isomorphism.

Source: derived here. -/
theorem scalar_three_rightDerived_isIso (n : ℕ) :
    IsIso (NatTrans.rightDerived τ₃ n) := by
  letI := scalar_three_target_isIso
  change IsIso (NatIso.rightDerived (asIso τ₃) n).hom
  infer_instance

/-- **Empty scalar-three kernel support.** The family
$n\mapsto\ker(\mathrm R^nτ_3)$ has empty support.

**Hypotheses.** $τ_3=3\,1_G$ for localization of integer modules at three.

**Source.** Every derived component is invertible and has zero kernel.

Source: derived here. -/
theorem scalar_three_kernel_support_empty :
    FunctorFamily.support (fun n => kernel (NatTrans.rightDerived τ₃ n)) = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  rintro n ⟨X, hX⟩
  letI := scalar_three_rightDerived_isIso n
  let ev := (evaluation C (ModuleCat.{0} A)).obj X
  let e : (kernel (NatTrans.rightDerived τ₃ n)).obj X ≅
      kernel ((NatTrans.rightDerived τ₃ n).app X) :=
    PreservesKernel.iso ev (NatTrans.rightDerived τ₃ n)
  exact hX (e.isZero_iff.mpr
    (isZero_kernel_of_mono ((NatTrans.rightDerived τ₃ n).app X)))

/-- **Empty scalar-three cokernel support.** The family
$n\mapsto\operatorname{coker}(\mathrm R^nτ_3)$ has empty support.

**Hypotheses.** $τ_3=3\,1_G$ for localization of integer modules at three.

**Source.** Every derived component is invertible and has zero cokernel.

Source: derived here. -/
theorem scalar_three_cokernel_support_empty :
    FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived τ₃ n)) = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  rintro n ⟨X, hX⟩
  letI := scalar_three_rightDerived_isIso n
  let ev := (evaluation C (ModuleCat.{0} A)).obj X
  let e : (cokernel (NatTrans.rightDerived τ₃ n)).obj X ≅
      cokernel ((NatTrans.rightDerived τ₃ n).app X) :=
    PreservesCokernel.iso ev (NatTrans.rightDerived τ₃ n)
  exact hX (e.isZero_iff.mpr
    (isZero_cokernel_of_epi ((NatTrans.rightDerived τ₃ n).app X)))

/-- **Nonzero degree-zero cohomology.** $\mathrm R^0G(T)\ne0$ for
$T=\mathbb Z/2\mathbb Z$.

**Hypotheses.** The exact localization functor $G$ at powers of three.

**Source.** $\mathrm R^0G\cong G$ and survival of $G(T)$.

Source: derived here. -/
theorem scalar_two_rightDerived_zero_object_not_isZero :
    ¬ IsZero ((G.rightDerived 0).obj torsionTwo) := by
  intro h
  exact localized_torsionTwo_not_isZero
    ((G.rightDerivedZeroIsoSelf.app torsionTwo).isZero_iff.mp h)

/-- **Zero degree-zero scalar-two map.** $(\mathrm R^0τ_2)_T=0$.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and exact localization
of integer modules at three.

**Source.** Degree-zero coefficient naturality and $(τ_2)_T=0$.

Source: derived here. -/
theorem scalar_two_rightDerived_zero_map_zero :
    (NatTrans.rightDerived τ₂ 0).app torsionTwo = 0 := by
  apply (cancel_epi (G.toRightDerivedZero.app torsionTwo)).mp
  rw [NatTrans.rightDerived_toRightDerivedZero, scalar_two_torsion_component_zero,
    zero_comp, comp_zero]

/-- **Nonmonic derived scalar two.** $(\mathrm R^0τ_2)_T$ is not monic.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and exact localization
at three, with nonzero $\mathrm R^0G(T)$.

**Source.** The zero endomorphism on a nonzero source.

Source: derived here. -/
theorem scalar_two_rightDerived_zero_not_mono :
    ¬ Mono ((NatTrans.rightDerived τ₂ 0).app torsionTwo) := by
  intro h
  letI := h
  exact scalar_two_rightDerived_zero_object_not_isZero
    (IsZero.of_mono_eq_zero ((NatTrans.rightDerived τ₂ 0).app torsionTwo)
      scalar_two_rightDerived_zero_map_zero)

/-- **Nonepic derived scalar two.** $(\mathrm R^0τ_2)_T$ is not epic.

**Hypotheses.** $τ_2=2\,1_G$, $T=\mathbb Z/2\mathbb Z$, and exact localization
at three, with nonzero $\mathrm R^0G(T)$.

**Source.** The zero endomorphism on a nonzero target.

Source: derived here. -/
theorem scalar_two_rightDerived_zero_not_epi :
    ¬ Epi ((NatTrans.rightDerived τ₂ 0).app torsionTwo) := by
  intro h
  letI := h
  exact scalar_two_rightDerived_zero_object_not_isZero
    (IsZero.of_epi_eq_zero ((NatTrans.rightDerived τ₂ 0).app torsionTwo)
      scalar_two_rightDerived_zero_map_zero)

/-- **Kernel boundary witness.** Zero is in the support of
$n\mapsto\ker(\mathrm R^nτ_2)$.

**Hypotheses.** The exact localization at three and $τ_2=2\,1_G$.

**Source.** The original nonzero defect at $T$ and degree-zero kernel comparison.

Source: derived here. -/
theorem scalar_two_zero_mem_kernel_support :
    0 ∈ FunctorFamily.support (fun n => kernel (NatTrans.rightDerived τ₂ n)) := by
  refine ⟨torsionTwo, ?_⟩
  intro h
  exact scalar_two_kernel_torsion_not_isZero
    (((NatTrans.rightDerivedZeroKernelIso τ₂).app torsionTwo).isZero_iff.mp h)

/-- **Cokernel boundary witness.** Zero is in the support of
$n\mapsto\operatorname{coker}(\mathrm R^nτ_2)$.

**Hypotheses.** The exact localization at three and $τ_2=2\,1_G$.

**Source.** The original nonzero defect at $T$ and degree-zero cokernel comparison.

Source: derived here. -/
theorem scalar_two_zero_mem_cokernel_support :
    0 ∈ FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived τ₂ n)) := by
  refine ⟨torsionTwo, ?_⟩
  intro h
  exact scalar_two_cokernel_torsion_not_isZero
    (((NatTrans.rightDerivedZeroCokernelIso τ₂).app torsionTwo).isZero_iff.mp h)

end MathlibExtTest.ThreeLocalizationScalarDefects
