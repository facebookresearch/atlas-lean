/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneObstructionWitnesses

/-!
# Linear coordinates for first-derived obstruction classes

For an original short exact sequence \(S\) and an additive left exact functor
\(F:C\to D\), the actual obstruction inclusion identifies
\(\operatorname{Hom}(T,\operatorname{coker}(Fg))\) with the morphisms
\(v:T\to R^1F(S.X_1)\) annihilated by \(R^1F(S.f)\).

These morphisms form the kernel of a native preadditive coyoneda linear map.
They therefore carry the natural \(\operatorname{End}(T)^{\mathrm{op}}\)-module
structure. The forward coordinate map is composition with the published
obstruction inclusion. Its inverse is the published universal obstruction
factor. No linearity of the coefficient functor over an additional ring is needed.

The object and morphism universes of the two abelian categories are independent.
All native resolution and derived-category contexts are retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The first-derived annihilator module.** For a short complex \(S\) in \(C\)
and a testing object \(T\in D\), this is the module of
\(v:T\to R^1F(S.X_1)\) with \(R^1F(S.f)\circ v=0\).
Its scalars are \(\operatorname{End}(T)^{\mathrm{op}}\), acting by precomposition.
The functor \(F\) is additive and left exact; \(C,D\) have the displayed native contexts.

Source: derived here. -/
def rightDerivedOneKernelClasses (S : ShortComplex C) (T : D) :
    Submodule (End T)ᵐᵒᵖ (T ⟶ (F.rightDerived 1).obj S.X₁) :=
  LinearMap.ker ((preadditiveCoyonedaObj T).map ((F.rightDerived 1).map S.f)).hom

/-- **Membership is the actual first-derived kernel equation.** For a testing
object \(T\), a morphism \(v:T\to R^1F(S.X_1)\) belongs to the annihilator
precisely when \(R^1F(S.f)\circ v=0\). The hypotheses are those of the module above.

Source: derived here. -/
theorem mem_rightDerivedOneKernelClasses_iff (S : ShortComplex C) (T : D)
    (v : T ⟶ (F.rightDerived 1).obj S.X₁) :
    v ∈ F.rightDerivedOneKernelClasses S T ↔ v ≫ (F.rightDerived 1).map S.f = 0 :=
  Iff.rfl

/-- **The obstruction inclusion is annihilated by the first-derived arrow.**
For an original short exact \(S\), its published inclusion
\(\operatorname{coker}(Fg)\to R^1F(S.X_1)\) composes to zero with \(R^1F(S.f)\).
This follows from its canonical identification with the native kernel inclusion.
The categories and functor have the displayed native and left-exact contexts.

Source: derived here. -/
theorem rightDerivedOneObstructionInclusion_comp_zero
    (S : ShortComplex C) (hS : S.ShortExact) :
    F.rightDerivedOneObstructionInclusion S hS ≫ (F.rightDerived 1).map S.f = 0 := by
  rw [← F.rightDerivedOneObstructionKernelIso_ι S hS, Category.assoc,
    kernel.condition, comp_zero]

/-- **The original obstruction projection supplies linear class coordinates.**
For original short exact \(S\), composition with its obstruction inclusion sends
\(q:T\to\operatorname{coker}(Fg)\) to an actual annihilated first-derived morphism.
The map is linear for \(\operatorname{End}(T)^{\mathrm{op}}\).
The hypotheses on \(F,C,D\) are the displayed ones; \(T\) is arbitrary.

Source: derived here. -/
def rightDerivedOneClassInclusion (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    (T ⟶ cokernel (F.map S.g)) →ₗ[(End T)ᵐᵒᵖ] F.rightDerivedOneKernelClasses S T where
  toFun q := ⟨q ≫ F.rightDerivedOneObstructionInclusion S hS, by
    change (q ≫ F.rightDerivedOneObstructionInclusion S hS) ≫
      (F.rightDerived 1).map S.f = 0
    rw [Category.assoc, rightDerivedOneObstructionInclusion_comp_zero, comp_zero]⟩
  map_add' q r := by
    apply Subtype.ext
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' a q := by
    apply Subtype.ext
    exact ((preadditiveCoyonedaObj T).map
      (F.rightDerivedOneObstructionInclusion S hS)).hom.map_smul a q

/-- **The coordinate map retains the original obstruction inclusion.**
For \(q:T\to\operatorname{coker}(Fg)\), the underlying first-derived morphism is
\(\operatorname{obs}_{F,S}\circ q\). The original short exact sequence and all
native category contexts are unchanged.

Source: derived here. -/
theorem rightDerivedOneClassInclusion_val (S : ShortComplex C) (hS : S.ShortExact)
    (T : D) (q : T ⟶ cokernel (F.map S.g)) :
    (F.rightDerivedOneClassInclusion S hS T q).val =
      q ≫ F.rightDerivedOneObstructionInclusion S hS :=
  rfl

/-- **The universal obstruction factor is a linear coordinate inverse.**
For original short exact \(S\) and arbitrary \(T\in D\), there is a canonical
\(\operatorname{End}(T)^{\mathrm{op}}\)-linear equivalence
\(\operatorname{Hom}(T,\operatorname{coker}(Fg))\cong\ker(R^1F(S.f)_*)\).
Its forward map is the original obstruction inclusion and its inverse is the
published universal factor. No expected comparison is assumed.

Source: derived here. -/
def rightDerivedOneClassLinearEquiv (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    (T ⟶ cokernel (F.map S.g)) ≃ₗ[(End T)ᵐᵒᵖ] F.rightDerivedOneKernelClasses S T where
  toFun := F.rightDerivedOneClassInclusion S hS T
  invFun v := F.rightDerivedOneObstructionFactor S hS v.val v.property
  left_inv q := by
    apply (cancel_mono (F.rightDerivedOneObstructionInclusion S hS)).mp
    exact F.rightDerivedOneObstructionFactor_inclusion S hS
      (F.rightDerivedOneClassInclusion S hS T q).val
      (F.rightDerivedOneClassInclusion S hS T q).property
  right_inv v := by
    apply Subtype.ext
    exact F.rightDerivedOneObstructionFactor_inclusion S hS v.val v.property
  map_add' := (F.rightDerivedOneClassInclusion S hS T).map_add
  map_smul' := (F.rightDerivedOneClassInclusion S hS T).map_smul

/-- **The inverse coordinate is the original universal factor.**
For an annihilated morphism \(v:T\to R^1F(S.X_1)\), the inverse coordinate
is the actual published factor through \(\operatorname{coker}(Fg)\).
The original sequence is short exact and the functor is additive and left exact.

Source: derived here. -/
theorem rightDerivedOneClassLinearEquiv_symm_apply
    (S : ShortComplex C) (hS : S.ShortExact) (T : D)
    (v : F.rightDerivedOneKernelClasses S T) :
    (F.rightDerivedOneClassLinearEquiv S hS T).symm v =
      F.rightDerivedOneObstructionFactor S hS v.val v.property :=
  rfl

/-- **Annihilated first-derived morphisms have unique linear coordinates.**
For original short exact \(S\), every class \(v\) has a unique
\(q:T\to\operatorname{coker}(Fg)\) whose composition with the obstruction
inclusion is its underlying morphism. This applies to every testing object \(T\).

Source: derived here. -/
theorem existsUnique_rightDerivedOneClassCoordinate
    (S : ShortComplex C) (hS : S.ShortExact) (T : D)
    (v : F.rightDerivedOneKernelClasses S T) :
    ∃! q : T ⟶ cokernel (F.map S.g), F.rightDerivedOneClassInclusion S hS T q = v := by
  refine ⟨(F.rightDerivedOneClassLinearEquiv S hS T).symm v, ?_, ?_⟩
  · exact (F.rightDerivedOneClassLinearEquiv S hS T).apply_symm_apply v
  · intro q hq
    exact (F.rightDerivedOneClassLinearEquiv S hS T).injective
      (hq.trans ((F.rightDerivedOneClassLinearEquiv S hS T).apply_symm_apply v).symm)

end CategoryTheory.Functor
