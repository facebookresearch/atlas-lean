/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassFunctor

/-!
# Vanishing criteria from actual universal obstruction classes

The identity of the original mapped cokernel supplies a canonical first-derived
class, tested by that cokernel itself. This class vanishes precisely when the
mapped original quotient map is epic. Thus one actual testing object detects
vanishing of the entire obstruction presheaf.

The more general annihilator groups vanish at every testing object exactly when
the first-derived original inclusion is monic. For an original short exact
sequence these two criteria agree through the published obstruction comparison.
The resulting failure witness is an actual first-derived morphism.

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

/-- **The identity gives an actual universal first-derived class.** For original
short exact \(S\), take \(T=\operatorname{coker}(Fg)\) and the identity coordinate.
Its class is the published obstruction inclusion itself. The functor is additive
and left exact in the displayed native category contexts.

Source: derived here. -/
def rightDerivedOneUniversalClass (S : ShortComplex C) (hS : S.ShortExact) :
    F.rightDerivedOneKernelClasses S (cokernel (F.map S.g)) :=
  F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g)) (𝟙 _)

/-- **The universal class retains the original obstruction inclusion.** Its
underlying morphism is exactly \(\operatorname{coker}(Fg)\to R^1F(S.X_1)\),
for the same original short exact sequence and displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneUniversalClass_val (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightDerivedOneUniversalClass S hS).val =
      F.rightDerivedOneObstructionInclusion S hS :=
  Category.id_comp _

/-- **Zero universal class forces every actual class to vanish.** For original
short exact \(S\), if the identity coordinate has zero class, then every
annihilator class at every testing object \(T\) is zero. Unique linear coordinates
and the actual cokernel identity supply the conclusion in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneClasses_zero_of_universalClass_zero
    (S : ShortComplex C) (hS : S.ShortExact)
    (h : F.rightDerivedOneUniversalClass S hS = 0) :
    ∀ T : D, ∀ v : F.rightDerivedOneKernelClasses S T, v = 0 := by
  have hid : (𝟙 (cokernel (F.map S.g))) = 0 := by
    apply (F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g))).injective
    simpa only [rightDerivedOneUniversalClass, LinearEquiv.map_zero] using h
  intro T v
  have hq : (F.rightDerivedOneClassLinearEquiv S hS T).symm v = 0 := by
    calc
      (F.rightDerivedOneClassLinearEquiv S hS T).symm v =
          (F.rightDerivedOneClassLinearEquiv S hS T).symm v ≫
            𝟙 (cokernel (F.map S.g)) := (Category.comp_id _).symm
      _ = 0 := by rw [hid, comp_zero]
  calc
    v = F.rightDerivedOneClassLinearEquiv S hS T
        ((F.rightDerivedOneClassLinearEquiv S hS T).symm v) :=
      ((F.rightDerivedOneClassLinearEquiv S hS T).apply_symm_apply v).symm
    _ = 0 := by rw [hq, LinearEquiv.map_zero]

/-- **All testing-object annihilators detect native monicity.** For any original
short complex \(S\), every class at every \(T\) is zero exactly when
\(R^1F(S.f)\) is monic. No short-exactness premise is needed here.
The categories and additive left-exact functor have the displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClasses_zero_iff_mono (S : ShortComplex C) :
    (∀ T : D, ∀ v : F.rightDerivedOneKernelClasses S T, v = 0) ↔
      Mono ((F.rightDerived 1).map S.f) := by
  constructor
  · intro h
    apply Preadditive.mono_of_cancel_zero
    intro T v hv
    exact congrArg Subtype.val (h T ⟨v, hv⟩)
  · intro h
    letI : Mono ((F.rightDerived 1).map S.f) := h
    intro T v
    apply Subtype.ext
    apply (cancel_mono ((F.rightDerived 1).map S.f)).mp
    simpa only [zero_comp] using v.property

/-- **The mapped quotient is epic exactly when every class vanishes.**
For original short exact \(S\), \(F(S.g)\) is epic if and only if all
first-derived annihilator classes at every \(T\) are zero. The published native
first-derived monicity criterion identifies the two conditions.
All displayed native and left-exact contexts are retained.

Source: derived here. -/
theorem epi_map_iff_rightDerivedOneClasses_zero (S : ShortComplex C)
    (hS : S.ShortExact) :
    Epi (F.map S.g) ↔ ∀ T : D, ∀ v : F.rightDerivedOneKernelClasses S T, v = 0 :=
  (F.epi_map_iff_mono_rightDerivedOne S hS).trans
    (F.rightDerivedOneClasses_zero_iff_mono S).symm

/-- **One actual universal class detects the mapped epimorphism.** For original
short exact \(S\), its universal class is zero exactly when \(F(S.g)\) is epic.
The testing object is the original mapped cokernel, rather than an assumed
obstruction outcome. All displayed native and left-exact contexts are retained.

Source: derived here. -/
theorem rightDerivedOneUniversalClass_zero_iff_epi (S : ShortComplex C)
    (hS : S.ShortExact) :
    F.rightDerivedOneUniversalClass S hS = 0 ↔ Epi (F.map S.g) := by
  constructor
  · intro h
    exact (F.epi_map_iff_rightDerivedOneClasses_zero S hS).mpr
      (F.rightDerivedOneClasses_zero_of_universalClass_zero S hS h)
  · intro h
    exact (F.epi_map_iff_rightDerivedOneClasses_zero S hS).mp h _ _

/-- **Failure of the mapped epimorphism has an actual universal witness.**
For original short exact \(S\), the universal first-derived class is nonzero
exactly when \(F(S.g)\) is not epic. Its underlying morphism is the original
obstruction inclusion. The native and left-exact contexts are displayed above.

Source: derived here. -/
theorem rightDerivedOneUniversalClass_ne_zero_iff_not_epi (S : ShortComplex C)
    (hS : S.ShortExact) :
    F.rightDerivedOneUniversalClass S hS ≠ 0 ↔ ¬ Epi (F.map S.g) :=
  not_congr (F.rightDerivedOneUniversalClass_zero_iff_epi S hS)

/-- **A failed mapped epimorphism gives a nonzero class at an actual object.**
For original short exact \(S\) with \(F(S.g)\) not epic, its mapped cokernel
supplies a testing object and the universal obstruction inclusion supplies the
nonzero annihilator class. All displayed native and left-exact contexts are retained.

Source: derived here. -/
theorem exists_nonzero_rightDerivedOneClass_of_not_epi (S : ShortComplex C)
    (hS : S.ShortExact) (h : ¬ Epi (F.map S.g)) :
    ∃ T : D, ∃ v : F.rightDerivedOneKernelClasses S T, v ≠ 0 :=
  ⟨cokernel (F.map S.g), F.rightDerivedOneUniversalClass S hS,
    (F.rightDerivedOneUniversalClass_ne_zero_iff_not_epi S hS).mpr h⟩

end CategoryTheory.Functor
