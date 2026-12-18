/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractCoefficient
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractYoneda
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Native covariant Ext exactness on the actual source kernel

For `r : Retract X Y`, the existing source-kernel groups are direct summands
of native `Ext Y - n`. A native exact-sequence lift can be projected by the
already-defined `sourceKernelPart`. Its target and right-Yoneda naturality
keep the same original image. The three native covariant exactness statements
therefore hold for the existing coefficient and graded kernel-product maps.

No Ext, kernel, boundary or long-exact-sequence factory is defined here.
The boundary is right composition with the actual native extension class;
it is distinct from the signed contravariant `Ext.δ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y)

/-- **The existing complementary projection fixes every actual source-kernel class.**
For `k : ker R_r` of degree `n` and target `Z`, \(K_r(k)=k\).

Source: the public source-kernel projection formula.
-/
private theorem part_on_kernel {Z : C} {n : ℕ} (k : sourceKernel r n Z) :
    sourceKernelPart r n Z k.val = k := by
  have hk : sourceRestriction r n Z k.val = 0 := k.property
  apply Subtype.ext
  rw [sourceKernelPart_val, hk, (sourceExtension r n Z).map_zero, sub_zero]

/-- **The existing complementary projection retains the original target coefficient map.**
For `α : Ext Y Z n`, `g : Z ⟶ T` and the actual `r`,
\(C_g(K_r\alpha)=K_r(\alpha[g])\).

Source: the public split-coordinate target naturality.
-/
private theorem coefficient_part {Z T : C} {n : ℕ}
    (α : Ext.{w} Y Z n) (g : Z ⟶ T) :
    sourceKernelCoefficient r n g (sourceKernelPart r n Z α) =
      sourceKernelPart r n T (α.comp (mk₀ g) (add_zero n)) := by
  exact (congrArg Prod.snd (sourceSplitEquiv_coefficient r n α g)).symm

section ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- **The actual consecutive kernel coefficient maps have zero composite.**
For `k : ker R_r` with target `S.X₁`, the actual sequence gives
\(C_{S.g}(C_{S.f}k)=0\).

Source: native Yoneda composition and the original short-complex zero law.
-/
private theorem coefficient_composite_zero {n : ℕ} (k : sourceKernel r n S.X₁) :
    sourceKernelCoefficient r n S.g (sourceKernelCoefficient r n S.f k) = 0 := by
  apply Subtype.ext
  change (k.val.comp (mk₀ S.f) (add_zero n)).comp (mk₀ S.g) (add_zero n) = 0
  rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, S.zero, mk₀_zero, comp_zero]

/-- **A native coefficient-killed class lifts through the actual first kernel coefficient map.**
For an actual short exact `S`, `r : Retract X Y` and
`k : ker R_r ⊆ Ext Y S.X₂ n`, \(C_{S.g}k=0\) gives
\(\exists\ell\in\mathcal K_r^n(S.X_1),\ C_{S.f}\ell=k\).
The source-kernel lift is earned by projecting a native Ext lift.

Source: native covariant exactness and the public complementary projection.
-/
include hS in
theorem coefficient_lift {n : ℕ} (k : sourceKernel r n S.X₂)
    (hk : sourceKernelCoefficient r n S.g k = 0) :
    ∃ ℓ : sourceKernel r n S.X₁, sourceKernelCoefficient r n S.f ℓ = k := by
  have hz : k.val.comp (mk₀ S.g) (add_zero n) = 0 :=
    congrArg (fun q : sourceKernel r n S.X₃ => q.val) hk
  obtain ⟨α, hα⟩ := covariant_sequence_exact₂ (X := Y) (hS := hS) k.val hz
  refine ⟨sourceKernelPart r n S.X₁ α, ?_⟩
  rw [coefficient_part, hα, part_on_kernel]

/-- **The original two coefficient maps are exact on the actual source-kernel group.**
For an actual short exact `S`, `r : Retract X Y` and degree `n`,
\(C_{S.g}k=0\iff\exists\ell,\ C_{S.f}\ell=k\).

Source: the earned kernel lift and native zero composite.
-/
include hS in
theorem coefficient_lift_iff {n : ℕ} (k : sourceKernel r n S.X₂) :
    sourceKernelCoefficient r n S.g k = 0 ↔
      ∃ ℓ : sourceKernel r n S.X₁, sourceKernelCoefficient r n S.f ℓ = k := by
  constructor
  · exact coefficient_lift r hS k
  · rintro ⟨ℓ, rfl⟩
    exact coefficient_composite_zero r ℓ

/-- **The actual coefficient map followed by its right-Yoneda boundary is zero.**
For `k : ker R_r` with target `S.X₂`, `e=hS.extClass` and `n+1=m`,
\((C_{S.g}k)\cdot e=0\).

Source: native covariant extension-class composition.
-/
private theorem boundary_after_coefficient_zero {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r n S.X₂) :
    sourceKernelRightComp r n hS.extClass h (sourceKernelCoefficient r n S.g k) = 0 := by
  apply Subtype.ext
  change (k.val.comp (mk₀ S.g) (add_zero n)).comp hS.extClass h = 0
  rw [comp_assoc_of_second_deg_zero, hS.comp_extClass, comp_zero]

/-- **A native boundary-zero kernel class lifts through the actual preceding coefficient map.**
For an actual short exact `S`, `r : Retract X Y`, `k ∈ K_rⁿ(S.X₃)` and
`n+1=m`, \(k\cdot[S]=0\) gives
\(\exists\ell\in K_r^n(S.X_2),\ C_{S.g}\ell=k\).

Source: native covariant exactness and the existing kernel projection.
-/
theorem boundary_zero_lift {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r n S.X₃)
    (hk : sourceKernelRightComp r n hS.extClass h k = 0) :
    ∃ ℓ : sourceKernel r n S.X₂, sourceKernelCoefficient r n S.g ℓ = k := by
  have hz : k.val.comp hS.extClass h = 0 :=
    congrArg (fun q : sourceKernel r m S.X₁ => q.val) hk
  obtain ⟨α, hα⟩ := covariant_sequence_exact₃ (X := Y) (hS := hS) k.val (hn₁ := h) hz
  refine ⟨sourceKernelPart r n S.X₂ α, ?_⟩
  rw [coefficient_part, hα, part_on_kernel]

/-- **The actual preceding coefficient image is exactly the zero-boundary kernel classes.**
For an actual short exact `S`, `r : Retract X Y` and `n+1=m`,
\(k\cdot[S]=0\iff\exists\ell,\ C_{S.g}\ell=k\).

Source: the earned boundary-zero lift and native zero composition.
-/
theorem boundary_zero_lift_iff {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r n S.X₃) :
    sourceKernelRightComp r n hS.extClass h k = 0 ↔
      ∃ ℓ : sourceKernel r n S.X₂, sourceKernelCoefficient r n S.g ℓ = k := by
  constructor
  · exact boundary_zero_lift r hS h k
  · rintro ⟨ℓ, rfl⟩
    exact boundary_after_coefficient_zero r hS h ℓ

/-- **The actual boundary followed by the first kernel coefficient map is zero.**
For `k ∈ K_rⁿ(S.X₃)`, `e=hS.extClass` and `n+1=m`,
\(C_{S.f}(k\cdot e)=0\).

Source: native extension-class composition with the original inclusion.
-/
private theorem coefficient_after_boundary_zero {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r n S.X₃) :
    sourceKernelCoefficient r m S.f (sourceKernelRightComp r n hS.extClass h k) = 0 := by
  apply Subtype.ext
  change (k.val.comp hS.extClass h).comp (mk₀ S.f) (add_zero m) = 0
  rw [comp_assoc_of_third_deg_zero, hS.extClass_comp, comp_zero]

/-- **A killed positive-degree coefficient class is an actual kernel right-Yoneda boundary.**
For an actual short exact `S`, `r : Retract X Y`, `n+1=m` and
`k ∈ K_rᵐ(S.X₁)`, \(C_{S.f}k=0\) gives
\(\exists\ell\in K_r^n(S.X_3),\ \ell\cdot[S]=k\).
No injectivity of the positive-degree coefficient map is assumed.

Source: native covariant exactness and existing right-product projection naturality.
-/
theorem previous_boundary_lift {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r m S.X₁)
    (hk : sourceKernelCoefficient r m S.f k = 0) :
    ∃ ℓ : sourceKernel r n S.X₃, sourceKernelRightComp r n hS.extClass h ℓ = k := by
  have hz : k.val.comp (mk₀ S.f) (add_zero m) = 0 :=
    congrArg (fun q : sourceKernel r m S.X₂ => q.val) hk
  obtain ⟨α, hα⟩ := covariant_sequence_exact₁ (X := Y) (hS := hS) k.val hz (hn₀ := h)
  refine ⟨sourceKernelPart r n S.X₃ α, ?_⟩
  rw [sourceKernelPart_comp, hα, part_on_kernel]

/-- **The preceding actual boundary image is exactly the killed positive-degree coefficient
classes.**
For an actual short exact `S`, `r : Retract X Y` and `n+1=m`,
\(C_{S.f}k=0\iff\exists\ell\in K_r^n(S.X_3),\ \ell\cdot[S]=k\).

Source: the earned native boundary lift and original zero composition.
-/
theorem previous_boundary_lift_iff {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r m S.X₁) :
    sourceKernelCoefficient r m S.f k = 0 ↔
      ∃ ℓ : sourceKernel r n S.X₃, sourceKernelRightComp r n hS.extClass h ℓ = k := by
  constructor
  · exact previous_boundary_lift r hS h k
  · rintro ⟨ℓ, rfl⟩
    exact coefficient_after_boundary_zero r hS h ℓ

end ShortExact

/-- **An actual target mono is injective on the degree-zero source-kernel coefficient group.**
For `r : Retract X Y`, `g : Z ⟶ T` and native `[Mono g]`,
\(C_g:K_r^0(Z)\to K_r^0(T)\) is injective. The statement is restricted to degree zero.

Source: the native degree-zero Ext coefficient injectivity theorem.
-/
theorem coefficient_injective_degree_zero_of_mono {Z T : C} (g : Z ⟶ T) [Mono g] :
    Function.Injective (sourceKernelCoefficient r 0 g) := by
  intro k ℓ h
  apply Subtype.ext
  exact postcomp_mk₀_injective_of_mono Y g
    (congrArg (fun q : sourceKernel r 0 T => q.val) h)

end CategoryTheory.Abelian.Ext.SourceKernelExact
