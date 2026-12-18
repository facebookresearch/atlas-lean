/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelExactSequences

/-!
# Actual boundary criteria for source-kernel coefficient maps

An actual short exact sequence gives the existing source-kernel coefficient
maps and right-Yoneda boundary. The preceding boundary vanishes precisely
when the positive-degree inclusion map is injective; the following boundary
vanishes precisely when the preceding quotient map is surjective.

These are conclusions about actual maps. No positive-degree injectivity,
surjectivity or global exactness is supplied as a proof premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y) {S : ShortComplex C} (hS : S.ShortExact)
  {n m : ℕ} (h : n + 1 = m)

/-- **The actual positive-degree inclusion is injective exactly when its preceding boundary is
zero.**
For `r : Retract X Y`, an actual short exact `S`, `e=hS.extClass` and `n+1=m`,
\(C_{S.f}:K_r^m(S.X_1)\to K_r^m(S.X_2)\) is injective if and only if
\((-\cdot e):K_r^n(S.X_3)\to K_r^m(S.X_1)\) is the zero map.

Source: the earned kernel boundary-image exactness.
-/
theorem coefficient_injective_iff_previous_boundary_zero :
    Function.Injective (sourceKernelCoefficient r m S.f) ↔
      sourceKernelRightComp r n hS.extClass h = 0 := by
  constructor
  · intro hi
    apply AddMonoidHom.ext
    intro k
    change sourceKernelRightComp r n hS.extClass h k = 0
    apply hi
    have hz := (previous_boundary_lift_iff r hS h
      (sourceKernelRightComp r n hS.extClass h k)).2 ⟨k, rfl⟩
    exact hz.trans (sourceKernelCoefficient r m S.f).map_zero.symm
  · intro hz
    intro k ℓ hkℓ
    have hd : sourceKernelCoefficient r m S.f (k - ℓ) = 0 := by
      rw [(sourceKernelCoefficient r m S.f).map_sub, hkℓ, sub_self]
    obtain ⟨a, ha⟩ := previous_boundary_lift r hS h (k - ℓ) hd
    apply sub_eq_zero.mp
    calc
      k - ℓ = sourceKernelRightComp r n hS.extClass h a := ha.symm
      _ = 0 := congrArg
        (fun d : sourceKernel r n S.X₃ →+ sourceKernel r m S.X₁ => d a) hz

/-- **The actual quotient coefficient map is surjective exactly when its following boundary is
zero.**
For `r : Retract X Y`, an actual short exact `S`, `e=hS.extClass` and `n+1=m`,
\(C_{S.g}:K_r^n(S.X_2)\to K_r^n(S.X_3)\) is surjective if and only if
\((-\cdot e):K_r^n(S.X_3)\to K_r^m(S.X_1)\) is the zero map.

Source: the earned kernel zero-boundary lift.
-/
theorem coefficient_surjective_iff_following_boundary_zero :
    Function.Surjective (sourceKernelCoefficient r n S.g) ↔
      sourceKernelRightComp r n hS.extClass h = 0 := by
  constructor
  · intro hs
    apply AddMonoidHom.ext
    intro k
    obtain ⟨ℓ, rfl⟩ := hs k
    exact (boundary_zero_lift_iff r hS h
      (sourceKernelCoefficient r n S.g ℓ)).2 ⟨ℓ, rfl⟩
  · intro hz
    intro k
    apply boundary_zero_lift r hS h k
    exact congrArg (fun d : sourceKernel r n S.X₃ →+ sourceKernel r m S.X₁ => d k) hz

/-- **A nonzero actual boundary class proves failure of positive-degree coefficient injectivity.**
For the original `r,S,n,m`, if `k ∈ K_rⁿ(S.X₃)` has \(k\cdot[S]\ne0\),
then `C_{S.f}` is not injective. The boundary class is an input witness,
not an assumed failure of the desired coefficient conclusion.

Source: the actual injectivity criterion.
-/
theorem coefficient_not_injective_of_boundary_ne_zero
    (k : sourceKernel r n S.X₃) (hk : sourceKernelRightComp r n hS.extClass h k ≠ 0) :
    ¬ Function.Injective (sourceKernelCoefficient r m S.f) := by
  intro hi
  have hz := (coefficient_injective_iff_previous_boundary_zero r hS h).1 hi
  apply hk
  exact congrArg (fun d : sourceKernel r n S.X₃ →+ sourceKernel r m S.X₁ => d k) hz

/-- **A nonzero actual boundary proves failure of the preceding coefficient surjectivity.**
For the original `r,S,n,m`, a class `k` with \(k\cdot[S]\ne0\)
cannot lie in the image of `C_{S.g}`.

Source: the actual surjectivity criterion.
-/
theorem coefficient_not_surjective_of_boundary_ne_zero
    (k : sourceKernel r n S.X₃) (hk : sourceKernelRightComp r n hS.extClass h k ≠ 0) :
    ¬ Function.Surjective (sourceKernelCoefficient r n S.g) := by
  intro hs
  have hz := (coefficient_surjective_iff_following_boundary_zero r hS h).1 hs
  apply hk
  exact congrArg (fun d : sourceKernel r n S.X₃ →+ sourceKernel r m S.X₁ => d k) hz

end CategoryTheory.Abelian.Ext.SourceKernelExact
