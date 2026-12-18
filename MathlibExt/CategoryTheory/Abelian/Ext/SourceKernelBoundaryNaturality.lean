/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceKernelExactSequences
public import MathlibExt.CategoryTheory.Abelian.Ext.SourceRetractExactFunctor

/-!
# Naturality of actual source-kernel boundaries and their lift witnesses

An actual morphism of short exact sequences transports the existing kernel
right-Yoneda boundary. An exact additive functor transports the same boundary
using its actual mapped short exact sequence and native extension-class law.
The original lift witnesses therefore transport without a comparison Iso,
an assumed vanishing conclusion or a new connecting-map factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceKernelExact

universe uC vC wC uD vD wD

section SequenceMorphism

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {X Y : C} (r : Retract X Y)
  {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
  (a : S₁ ⟶ S₂) {n m : ℕ} (h : n + 1 = m)

/-- **An actual short-exact-sequence morphism intertwines the kernel boundary.**
For `r : Retract X Y`, actual `h₁,h₂,a`, `k ∈ K_rⁿ(S₁.X₃)` and `n+1=m`,
\(C_{a_1}(k\cdot[S_1])=(C_{a_3}k)\cdot[S_2]\).
The sequence morphism supplies the original endpoint squares.

Source: native extension-class naturality and graded Yoneda associativity.
-/
theorem boundary_naturality (k : sourceKernel r n S₁.X₃) :
    sourceKernelCoefficient r m a.τ₁ (sourceKernelRightComp r n h₁.extClass h k) =
      sourceKernelRightComp r n h₂.extClass h (sourceKernelCoefficient r n a.τ₃ k) := by
  apply Subtype.ext
  change (k.val.comp h₁.extClass h).comp (mk₀ a.τ₁) (add_zero m) =
    (k.val.comp (mk₀ a.τ₃) (add_zero n)).comp h₂.extClass h
  rw [comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_naturality h₁ h₂ a]
  exact (comp_assoc_of_second_deg_zero k.val (mk₀ a.τ₃) h₂.extClass h).symm

/-- **An actual kernel boundary witness transports through the original sequence morphism.**
For the same `r,h₁,h₂,a,n,m`, an actual equation \(k\cdot[S_1]=\ell\)
gives \((C_{a_3}k)\cdot[S_2]=C_{a_1}\ell\).

Source: the actual boundary naturality square.
-/
theorem boundary_lift_naturality (k : sourceKernel r n S₁.X₃)
    (ℓ : sourceKernel r m S₁.X₁) (hk : sourceKernelRightComp r n h₁.extClass h k = ℓ) :
    sourceKernelRightComp r n h₂.extClass h (sourceKernelCoefficient r n a.τ₃ k) =
      sourceKernelCoefficient r m a.τ₁ ℓ := by
  calc
    _ = sourceKernelCoefficient r m a.τ₁ (sourceKernelRightComp r n h₁.extClass h k) :=
      (boundary_naturality r h₁ h₂ a h k).symm
    _ = _ := congrArg (sourceKernelCoefficient r m a.τ₁) hk

end SequenceMorphism

section ExactFunctor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) {S : ShortComplex C} (hS : S.ShortExact)
  {n m : ℕ} (h : n + 1 = m)

/-- **An exact functor transports the actual kernel boundary to its mapped short exact sequence.**
For independent C/D object, Hom and Ext worlds, exact additive `F`, actual `r,hS`,
`k ∈ K_rⁿ(S.X₃)` and `n+1=m`,
\(F_*^{\ker}(k\cdot[S])=(F_*^{\ker}k)\cdot[F(S)]\).
The mapped extension class is native `hS.map_of_exact F`, not an expected comparison.

Source: native exact-functor Ext composition and extension-class transport.
-/
theorem boundary_mapExactFunctor (k : sourceKernel r n S.X₃) :
    sourceKernelMapExactFunctor F r m (sourceKernelRightComp r n hS.extClass h k) =
      sourceKernelRightComp (r.map F) n (hS.map_of_exact F).extClass h
        (sourceKernelMapExactFunctor F r n k) := by
  apply Subtype.ext
  change (k.val.comp hS.extClass h).mapExactFunctor F =
    (k.val.mapExactFunctor F).comp (hS.map_of_exact F).extClass h
  rw [mapExactFunctor_comp, mapExactFunctor_extClass]

/-- **The actual kernel boundary lift transports under the same exact functor.**
For `F,r,hS,n,m` as above, the original witness \(k\cdot[S]=\ell\)
gives \((F_*^{\ker}k)\cdot[F(S)]=F_*^{\ker}\ell\).

Source: the actual mapped kernel boundary square.
-/
theorem boundary_lift_mapExactFunctor (k : sourceKernel r n S.X₃)
    (ℓ : sourceKernel r m S.X₁) (hk : sourceKernelRightComp r n hS.extClass h k = ℓ) :
    sourceKernelRightComp (r.map F) n (hS.map_of_exact F).extClass h
        (sourceKernelMapExactFunctor F r n k) = sourceKernelMapExactFunctor F r m ℓ := by
  calc
    _ = sourceKernelMapExactFunctor F r m (sourceKernelRightComp r n hS.extClass h k) :=
      (boundary_mapExactFunctor F r hS h k).symm
    _ = _ := congrArg (sourceKernelMapExactFunctor F r m) hk

end ExactFunctor

end CategoryTheory.Abelian.Ext.SourceKernelExact
