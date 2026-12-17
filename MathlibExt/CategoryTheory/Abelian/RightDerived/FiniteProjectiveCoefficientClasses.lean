/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotientComposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientAdditivity
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AdditiveComparison
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Actual native derived coefficient classes in each degree

Native right derivation sends an original coefficient transformation to
its actual derived coefficient map. Composing the proved additive assignment
with the finite-projective quotient projection yields an integer-linear map
into the coefficient class module of the two actual derived functors.

The quotient is formed separately in each derived degree. Composition with
other actual derived coefficients is computed by the native composition law;
zero classes mean precisely vanishing on all finite projective source modules.
No descent from an unrelated original coefficient quotient is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F G H : ModuleCat.{vM} R ⥤ E} [F.Additive] [G.Additive] [H.Additive]

/-- **The actual derived coefficient class is integer-linear in its coefficient.**
In degree \(n\), the map is
\(\alpha\mapsto[R^n\alpha]\in Q(R^nF,R^nG)\).

**Context.** The arbitrary ring is small in the carrier universe and
the target is abelian. The native additive coefficient assignment is already
proved by injective comparisons and is reused via its integer-linear map.

Source: derived here. -/
def nativeDerivedClass (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (n : ℕ) :
    (F ⟶ G) →ₗ[ℤ] Class (F.rightDerived n) (G.rightDerived n) :=
  (classProjection (F.rightDerived n) (G.rightDerived n)).comp
    (MathlibExt.DerivedCoefficient.nativeRightDerivedAddMonoidHom F G n).toIntLinearMap

/-- **The class assignment retains the original native derived map.**
For \(\alpha:F\Rightarrow G\), its value is exactly \([R^n\alpha]\).

Source: derived here. -/
@[simp] theorem nativeDerivedClass_apply (n : ℕ) (α : F ⟶ G) :
    nativeDerivedClass F G n α =
      classProjection (F.rightDerived n) (G.rightDerived n) (NatTrans.rightDerived α n) := rfl

/-- **Derived class zero is actual finite-projective derived coefficient zero.**
One has \([R^n\alpha]=0\) if and only if \((R^n\alpha)_M=0\)
for every finite projective \(M\).

**Context.** All coefficient objects and maps are the native derived ones;
additivity of the derived functors is earned by the actual comparison API.

Source: derived here. -/
theorem nativeDerivedClass_eq_zero_iff (n : ℕ) (α : F ⟶ G) :
    nativeDerivedClass F G n α = 0 ↔ ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → (NatTrans.rightDerived α n).app M = 0 := by
  exact classProjection_eq_zero_iff (F.rightDerived n) (G.rightDerived n)
    (NatTrans.rightDerived α n)

/-- **Native derived classes preserve integer linear combinations.**
For \(a,b\in\mathbb Z\), one has
\([R^n(a\alpha+b\beta)]=a[R^n\alpha]+b[R^n\beta]\).

**Context.** The canonical integer action on the coefficient hom groups
is used, rather than a scalar-linear functor class over the arbitrary ring.

Source: derived here. -/
theorem nativeDerivedClass_linear_combination (n : ℕ) (a b : ℤ) (α β : F ⟶ G) :
    nativeDerivedClass F G n (a • α + b • β) =
      a • nativeDerivedClass F G n α + b • nativeDerivedClass F G n β := by
  rw [map_add, map_smul, map_smul]

/-- **Actual derived postcomposition is computed in the original coefficient order.**
For \(\alpha:F\Rightarrow G\), \(\beta:G\Rightarrow H\), the equation
is \([R^n(\alpha\beta)]=\operatorname{post}_{R^n\beta}([R^n\alpha])\).

**Context.** All three functors are additive; the native derived
coefficient composition theorem supplies the equation without a new comparison.

Source: derived here. -/
theorem nativeDerivedClass_comp (n : ℕ) (α : F ⟶ G) (β : G ⟶ H) :
    nativeDerivedClass F H n (α ≫ β) =
      postcomp (NatTrans.rightDerived β n) (nativeDerivedClass F G n α) := by
  rw [nativeDerivedClass_apply, nativeDerivedClass_apply, postcomp_classProjection,
    NatTrans.rightDerived_comp]

/-- **A mono actual derived generator postfactor cancels a zero derived class.**
If \((R^n\beta)_R\) is mono, then
\([R^n(\alpha\beta)]=0\iff[R^n\alpha]=0\).

**Context.** Monomorphism is assumed only for the displayed actual
derived component. It is not inferred from a source mono by unearned exactness.

Source: derived here. -/
theorem nativeDerivedClass_comp_zero_iff_of_generator_mono (n : ℕ)
    (α : F ⟶ G) (β : G ⟶ H)
    [Mono ((NatTrans.rightDerived β n).app (ModuleCat.of R (Shrink.{vM} R)))] :
    nativeDerivedClass F H n (α ≫ β) = 0 ↔ nativeDerivedClass F G n α = 0 := by
  rw [nativeDerivedClass_comp]
  constructor
  · intro h
    apply postcomp_injective_of_generator_mono (NatTrans.rightDerived β n)
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

end MathlibExt.FiniteProjectiveCoefficientQuotient
