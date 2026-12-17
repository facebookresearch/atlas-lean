/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Degree-zero defects of coefficient transformations

For additive left exact $F,G:C\to D$ and $α:F\to G$, the canonical
comparisons $e_F:\mathrm R^0F\cong F$ and $e_G:\mathrm R^0G\cong G$ identify
$\ker(\mathrm R^0α)$ with $\ker α$ and
$\operatorname{coker}(\mathrm R^0α)$ with $\operatorname{coker}α$ as functors.
Their inclusions and projections commute with the comparisons. In particular,
a nonzero defect in degree zero is detected on the original coefficient map.

**Hypotheses.** $C,D$ are abelian, $C$ has injective resolutions, and both
coefficient functors are additive and preserve finite limits.

**Source.** Naturality of the degree-zero comparison and kernel/cokernel
universal properties.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- **Degree-zero kernel comparison.** For $α:F\to G$, the canonical
comparisons $e_F:\mathrm R^0F\cong F$, $e_G:\mathrm R^0G\cong G$ induce
$k:\ker(\mathrm R^0α)\cong\ker α$ as functors $C\to D$.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** The degree-zero naturality square and the kernel universal property.

Source: derived here. -/
def rightDerivedZeroKernelIso (α : F ⟶ G) :
    kernel (NatTrans.rightDerived α 0) ≅ kernel α :=
  kernel.mapIso (f := NatTrans.rightDerived α 0) α
    F.rightDerivedZeroIsoSelf G.rightDerivedZeroIsoSelf
    (by
      apply NatTrans.ext'
      funext X
      exact NatTrans.rightDerived_zeroIsoSelf α X)

/-- **Degree-zero cokernel comparison.** For $α:F\to G$, the canonical
comparisons $e_F:\mathrm R^0F\cong F$, $e_G:\mathrm R^0G\cong G$ induce
$c:\operatorname{coker}(\mathrm R^0α)\cong\operatorname{coker}α$ as functors.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** The degree-zero naturality square and the cokernel universal property.

Source: derived here. -/
def rightDerivedZeroCokernelIso (α : F ⟶ G) :
    cokernel (NatTrans.rightDerived α 0) ≅ cokernel α :=
  cokernel.mapIso (f := NatTrans.rightDerived α 0) α
    F.rightDerivedZeroIsoSelf G.rightDerivedZeroIsoSelf
    (by
      apply NatTrans.ext'
      funext X
      exact NatTrans.rightDerived_zeroIsoSelf α X)

/-- **Degree-zero kernel inclusion.** For $α:F\to G$, its canonical kernel
comparison $k$ satisfies $i_α\circ k=e_F\circ i_{\mathrm R^0α}$, with
$e_F:\mathrm R^0F\cong F$ and the two kernel inclusions $i$.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** The defining kernel lift.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem rightDerivedZeroKernelIso_hom_ι (α : F ⟶ G) :
    (rightDerivedZeroKernelIso α).hom ≫ kernel.ι α =
      kernel.ι (NatTrans.rightDerived α 0) ≫ F.rightDerivedZeroIsoSelf.hom := by
  simp [rightDerivedZeroKernelIso, kernel.mapIso, kernel.map]

/-- **Degree-zero cokernel projection.** For $α:F\to G$, its canonical
cokernel comparison $c$ satisfies
$c\circ π_{\mathrm R^0α}=π_α\circ e_G$, with $e_G:\mathrm R^0G\cong G$.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** The defining cokernel descent.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem rightDerivedZeroCokernelIso_π_hom (α : F ⟶ G) :
    cokernel.π (NatTrans.rightDerived α 0) ≫ (rightDerivedZeroCokernelIso α).hom =
      G.rightDerivedZeroIsoSelf.hom ≫ cokernel.π α := by
  simp [rightDerivedZeroCokernelIso, cokernel.mapIso, cokernel.map]

/-- **Degree-zero kernel support criterion.** For $α:F\to G$, degree zero
belongs to the support of $n\mapsto\ker(\mathrm R^nα)$ iff
$(\ker α)(X)\ne0$ for some $X\in C$.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** Evaluation of the canonical degree-zero kernel comparison.

Source: derived here. -/
theorem zero_mem_rightDerived_kernel_support_iff (α : F ⟶ G) :
    0 ∈ FunctorFamily.support (fun n => kernel (NatTrans.rightDerived α n)) ↔
      ∃ X : C, ¬ IsZero ((kernel α).obj X) := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro h
    exact hX (((rightDerivedZeroKernelIso α).app X).isZero_iff.mpr h)
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro h
    exact hX (((rightDerivedZeroKernelIso α).app X).isZero_iff.mp h)

/-- **Degree-zero cokernel support criterion.** For $α:F\to G$, degree zero
belongs to the support of $n\mapsto\operatorname{coker}(\mathrm R^nα)$ iff
$(\operatorname{coker}α)(X)\ne0$ for some $X\in C$.

**Hypotheses.** Abelian $C,D$, injective resolutions in $C$, and additive
left exact $F,G:C\to D$.

**Source.** Evaluation of the canonical degree-zero cokernel comparison.

Source: derived here. -/
theorem zero_mem_rightDerived_cokernel_support_iff (α : F ⟶ G) :
    0 ∈ FunctorFamily.support (fun n => cokernel (NatTrans.rightDerived α n)) ↔
      ∃ X : C, ¬ IsZero ((cokernel α).obj X) := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro h
    exact hX (((rightDerivedZeroCokernelIso α).app X).isZero_iff.mpr h)
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro h
    exact hX (((rightDerivedZeroCokernelIso α).app X).isZero_iff.mp h)

end CategoryTheory.NatTrans
