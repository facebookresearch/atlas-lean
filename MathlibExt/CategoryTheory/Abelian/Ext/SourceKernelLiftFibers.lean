/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelCoefficientCriteria

/-!
# Actual ambiguity and uniqueness of kernel coefficient lifts

The native preceding boundary measures the difference between two original
positive-degree inclusion lifts. For an actual killed class, uniqueness of
its lift is equivalent to the zero boundary map. Degree zero instead uses
the actual mono inclusion. The quotient coefficient map has its own kernel,
given by the original preceding coefficient image.

These are criteria for actual fibers and maps, not new quotient or lift factories.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (r : Retract X Y) {S : ShortComplex C} (hS : S.ShortExact)

/-- **Two actual positive-degree inclusion lifts differ by a preceding kernel boundary.**
For `r : Retract X Y`, actual short exact `S`, `n+1=m`, and
`a,b ∈ K_rᵐ(S.X₁)`,
\(C_{S.f}a=C_{S.f}b\iff\exists c\in K_r^n(S.X_3),\ c[S]=a-b\).

Source: the earned preceding-boundary exactness and additive coefficient maps.
-/
theorem inclusion_fiber_difference_iff {n m : ℕ} (h : n + 1 = m)
    (a b : sourceKernel r m S.X₁) :
    sourceKernelCoefficient r m S.f a = sourceKernelCoefficient r m S.f b ↔
      ∃ c : sourceKernel r n S.X₃, sourceKernelRightComp r n hS.extClass h c = a - b := by
  rw [← previous_boundary_lift_iff r hS h (a - b),
    (sourceKernelCoefficient r m S.f).map_sub, sub_eq_zero]

/-- **An actual killed positive-degree class has a unique inclusion lift exactly when the boundary
is zero.**
For `r : Retract X Y`, actual short exact `S`, `n+1=m`, and
`k ∈ K_rᵐ(S.X₂)` with `C_{S.g}k=0`,
\((\exists!a,\ C_{S.f}a=k)\iff(-\cdot[S])=0\).
No uniqueness or positive-degree coefficient injectivity is assumed.

Source: the earned lift and actual injectivity/boundary criterion.
-/
theorem inclusion_lift_unique_iff_boundary_zero {n m : ℕ} (h : n + 1 = m)
    (k : sourceKernel r m S.X₂) (hk : sourceKernelCoefficient r m S.g k = 0) :
    (∃! a : sourceKernel r m S.X₁, sourceKernelCoefficient r m S.f a = k) ↔
      sourceKernelRightComp r n hS.extClass h = 0 := by
  constructor
  · rintro ⟨a₀, ha₀, hu⟩
    apply (coefficient_injective_iff_previous_boundary_zero r hS h).1
    intro a b hab
    have hd : sourceKernelCoefficient r m S.f (a - b) = 0 := by
      rw [(sourceKernelCoefficient r m S.f).map_sub, hab, sub_self]
    have hsum : sourceKernelCoefficient r m S.f (a₀ + (a - b)) = k := by
      rw [(sourceKernelCoefficient r m S.f).map_add, hd, add_zero, ha₀]
    have heq := hu (a₀ + (a - b)) hsum
    have heq' : a₀ + (a - b) = a₀ + 0 := heq.trans (add_zero a₀).symm
    exact sub_eq_zero.mp (add_left_cancel heq')
  · intro hz
    obtain ⟨a, ha⟩ := coefficient_lift r hS k hk
    refine ⟨a, ha, ?_⟩
    intro b hb
    exact (coefficient_injective_iff_previous_boundary_zero r hS h).2 hz (hb.trans ha.symm)

/-- **The actual degree-zero killed coefficient class has a unique native kernel lift.**
For `r : Retract X Y`, actual short exact `S` and `k ∈ K_r⁰(S.X₂)`,
\(C_{S.g}k=0\Longrightarrow\exists!a\in K_r^0(S.X_1),\ C_{S.f}a=k\).
The native mono inclusion is used only in degree zero.

Source: the earned lift and native degree-zero coefficient injectivity.
-/
include hS in
theorem inclusion_lift_unique_degree_zero (k : sourceKernel r 0 S.X₂)
    (hk : sourceKernelCoefficient r 0 S.g k = 0) :
    ∃! a : sourceKernel r 0 S.X₁, sourceKernelCoefficient r 0 S.f a = k := by
  letI : Mono S.f := hS.mono_f
  obtain ⟨a, ha⟩ := coefficient_lift r hS k hk
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact coefficient_injective_degree_zero_of_mono r S.f (hb.trans ha.symm)

/-- **The actual quotient coefficient is injective exactly when its preceding coefficient image is
zero.**
For `r : Retract X Y`, actual short exact `S` and degree `n`,
\(C_{S.g}\text{ injective}\iff C_{S.f}=0\) on the original source-kernel groups.

Source: the earned coefficient-image exactness.
-/
include hS in
theorem quotient_coefficient_injective_iff_previous_coefficient_zero {n : ℕ} :
    Function.Injective (sourceKernelCoefficient r n S.g) ↔ sourceKernelCoefficient r n S.f = 0 := by
  constructor
  · intro hi
    apply AddMonoidHom.ext
    intro a
    change sourceKernelCoefficient r n S.f a = 0
    apply hi
    have hz := (coefficient_lift_iff r hS (sourceKernelCoefficient r n S.f a)).2 ⟨a, rfl⟩
    exact hz.trans (sourceKernelCoefficient r n S.g).map_zero.symm
  · intro hz
    intro a b hab
    have hd : sourceKernelCoefficient r n S.g (a - b) = 0 := by
      rw [(sourceKernelCoefficient r n S.g).map_sub, hab, sub_self]
    obtain ⟨c, hc⟩ := coefficient_lift r hS (a - b) hd
    apply sub_eq_zero.mp
    calc
      a - b = sourceKernelCoefficient r n S.f c := hc.symm
      _ = 0 := congrArg (fun f : sourceKernel r n S.X₁ →+ sourceKernel r n S.X₂ => f c) hz

end CategoryTheory.Abelian.Ext.SourceKernelExact
