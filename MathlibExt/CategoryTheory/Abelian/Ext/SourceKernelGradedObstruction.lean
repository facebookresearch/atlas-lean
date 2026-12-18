/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelCoefficientCriteria

/-!
# Actual graded product obstructions from the two native Ext sequences

A positive-degree source-kernel class killed by the original inclusion is
an actual covariant right-Yoneda boundary. Its product with another Ext class
is the product of that lift with the native extension-class obstruction.
When the latter obstruction vanishes, native contravariant exactness gives
an actual extension of the right factor through the original middle object.

The two native boundaries and their degrees are retained literally. No
nonzero product, extension lift, or connecting-map factory is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y T : C} (r : Retract X Y) {S : ShortComplex C} (hS : S.ShortExact)

/-- **A killed positive-degree kernel product retains an actual graded obstruction lift.**
For `r : Retract X Y`, actual short exact `S`, `k ∈ K_rᵖ⁺¹(S.X₁)` with
`C_{S.f}k=0`, and `β : Ext S.X₁ T q`, there is an original
`a ∈ K_rᵖ(S.X₃)` with \(a[S]=k\) and \(k\beta=a([S]\beta)\).
The degrees on both sides are the actual `(p+1)+q`.

Source: the earned covariant kernel lift and native graded associativity.
-/
theorem right_product_obstruction_lift {p q : ℕ}
    (k : sourceKernel r (p + 1) S.X₁) (β : Ext.{w} S.X₁ T q)
    (hk : sourceKernelCoefficient r (p + 1) S.f k = 0) :
    ∃ a : sourceKernel r p S.X₃,
      sourceKernelRightComp r p hS.extClass rfl a = k ∧
        sourceKernelRightComp r (p + 1) β rfl k =
          sourceKernelRightComp r p (hS.extClass.comp β rfl)
            (Nat.add_assoc p 1 q).symm a := by
  obtain ⟨a, ha⟩ := previous_boundary_lift r hS rfl k hk
  refine ⟨a, ha, ?_⟩
  rw [← ha]
  apply Subtype.ext
  exact comp_assoc a.val hS.extClass β rfl rfl rfl

/-- **An actual right factor extends through the middle object exactly when its native obstruction
vanishes.**
For actual short exact `S` and `β : Ext S.X₁ T q`,
\([S]\beta=0\iff\exists\gamma\in\operatorname{Ext}^q(S.X_2,T),\ [S.f]\gamma=\beta\).
The native contravariant class product has degree `1+q`.

Source: native contravariant Ext exactness and extension-class zero composition.
-/
theorem right_factor_lift_iff {q : ℕ} (β : Ext.{w} S.X₁ T q) :
    hS.extClass.comp β rfl = 0 ↔
      ∃ γ : Ext.{w} S.X₂ T q, (mk₀ S.f).comp γ (zero_add q) = β := by
  constructor
  · intro hz
    exact contravariant_sequence_exact₁ (hS := hS) (Y := T) β (hn₁ := rfl) hz
  · rintro ⟨γ, rfl⟩
    exact hS.extClass_comp_assoc γ

/-- **The two actual native obstructions annihilate the original graded kernel product.**
For `r : Retract X Y`, actual short exact `S`, a positive-degree
`k ∈ K_rᵖ⁺¹(S.X₁)` killed by `C_{S.f}`, and `β : Ext S.X₁ T q`
with \([S]\beta=0\), the actual product \(k\beta\) is zero.
Neither input assumes this desired product vanishes.

Source: the original graded obstruction lift.
-/
theorem right_product_zero_of_two_obstructions {p q : ℕ}
    (k : sourceKernel r (p + 1) S.X₁) (β : Ext.{w} S.X₁ T q)
    (hk : sourceKernelCoefficient r (p + 1) S.f k = 0)
    (hβ : hS.extClass.comp β rfl = 0) :
    sourceKernelRightComp r (p + 1) β rfl k = 0 := by
  obtain ⟨a, _, ha⟩ := right_product_obstruction_lift r hS k β hk
  apply Subtype.ext
  have hv := congrArg (fun b : sourceKernel r ((p + 1) + q) T => b.val) ha
  change k.val.comp β rfl = 0
  calc
    _ = a.val.comp (hS.extClass.comp β rfl) (Nat.add_assoc p 1 q).symm := hv
    _ = 0 := by rw [hβ, comp_zero]

/-- **An original middle-object extension annihilates every killed positive-degree kernel class.**
For `r : Retract X Y`, actual short exact `S`, `k ∈ K_rᵖ⁺¹(S.X₁)`
killed by `C_{S.f}` and arbitrary `γ : Ext S.X₂ T q`,
\(k([S.f]\gamma)=0\). The right factor is the actual displayed extension.

Source: the native right-factor obstruction criterion.
-/
theorem right_product_zero_of_original_extension {p q : ℕ}
    (k : sourceKernel r (p + 1) S.X₁) (γ : Ext.{w} S.X₂ T q)
    (hk : sourceKernelCoefficient r (p + 1) S.f k = 0) :
    sourceKernelRightComp r (p + 1) ((mk₀ S.f).comp γ (zero_add q)) rfl k = 0 := by
  apply right_product_zero_of_two_obstructions r hS k _ hk
  exact (right_factor_lift_iff hS ((mk₀ S.f).comp γ (zero_add q))).2 ⟨γ, rfl⟩

end CategoryTheory.Abelian.Ext.SourceKernelExact
