/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectivePresentation
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The native projective cover of an arbitrary functor value

For an arbitrary functor $F:\mathcal C\to\mathcal D$ with enough projectives in
$\mathcal D$, the existing native cover of $F(X)$ gives an actual short exact
kernel sequence. Native projectivity lifts each original endomorphism of $F(X)$
to a map of this same sequence. No preservation of projectives by $F$ is used.

Source: derived here.
-/

@[expose] public section

noncomputable section

universe v v' u u' uA

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [EnoughProjectives D]
variable (F : C ⥤ D) (X : C)

/-- **The same native projective-cover kernel sequence.** For arbitrary $F$ and
$X$, use the existing epimorphism $\pi:\operatorname{Projective.over}(F(X))\to F(X)$
and its native kernel sequence. The quotient object is literally $F(X)$.

Source: derived here.
-/
abbrev coefficientProjectiveKernelSequence : ShortComplex D :=
  ShortComplex.kernelSequence (Projective.π (F.obj X))

/-- **The original kernel sequence is short exact.** For arbitrary $F$ and $X$,
the native projective-cover sequence is exact, its kernel inclusion is monic,
and its original cover projection is epic.

Source: derived here.
-/
theorem coefficientProjectiveKernelSequence_shortExact :
    (F.coefficientProjectiveKernelSequence X).ShortExact where
  exact := ShortComplex.kernelSequence_exact (Projective.π (F.obj X))
  mono_f := inferInstance
  epi_g := inferInstance

/-- **The literal original quotient object.** For arbitrary $F$ and $X$, the
right object of the computed native projective kernel sequence is the original
functor value $F(X)$.

Source: derived here.
-/
@[simp] theorem coefficientProjectiveKernelSequence_X₃ :
    (F.coefficientProjectiveKernelSequence X).X₃ = F.obj X := rfl

/-- **The native lift of an original functor-value endomorphism.** For arbitrary
$F$, $X$ and $a\in\operatorname{End}(F(X))$, native projectivity factors $\pi a$
through the original cover $\pi$, giving a map of the same projective object.

Source: derived here.
-/
def coefficientProjectiveCoverLift (a : End (F.obj X)) :
    Projective.over (F.obj X) ⟶ Projective.over (F.obj X) :=
  Projective.factorThru (Projective.π (F.obj X) ≫ a.asHom)
    (Projective.π (F.obj X))

/-- **The lift retains the original augmentation equation.** For arbitrary $F$,
$X$ and $a\in\operatorname{End}(F(X))$, the computed cover lift satisfies
$\widetilde a\,\pi=\pi a$ for the same original projection $\pi$.

Source: derived here.
-/
theorem coefficientProjectiveCoverLift_comp_π (a : End (F.obj X)) :
    F.coefficientProjectiveCoverLift X a ≫ Projective.π (F.obj X) =
      Projective.π (F.obj X) ≫ a.asHom :=
  Projective.factorThru_comp _ _

/-- **The computed map of the original kernel sequence.** For arbitrary $F$,
$X$ and $a\in\operatorname{End}(F(X))$, restrict its native cover lift to the
original kernel. The resulting sequence map has quotient component exactly $a$.

Source: derived here.
-/
def coefficientProjectiveKernelSequenceMap (a : End (F.obj X)) :
    F.coefficientProjectiveKernelSequence X ⟶ F.coefficientProjectiveKernelSequence X where
  τ₁ := kernel.lift (Projective.π (F.obj X))
    (kernel.ι (Projective.π (F.obj X)) ≫ F.coefficientProjectiveCoverLift X a) (by
      rw [Category.assoc, coefficientProjectiveCoverLift_comp_π,
        ← Category.assoc, kernel.condition, zero_comp])
  τ₂ := F.coefficientProjectiveCoverLift X a
  τ₃ := a.asHom
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := F.coefficientProjectiveCoverLift_comp_π X a

/-- **The original quotient reader of the sequence map.** For arbitrary $F$,
$X$ and $a\in\operatorname{End}(F(X))$, the right component of the computed map
of the native projective kernel sequence is the original endomorphism $a$.

Source: derived here.
-/
@[simp] theorem coefficientProjectiveKernelSequenceMap_τ₃ (a : End (F.obj X)) :
    (F.coefficientProjectiveKernelSequenceMap X a).τ₃ = a.asHom := rfl

variable {A : Type uA} [Ring A] (θ : A →+* End F)

/-- **A natural source coefficient on the original projective cover.** For
arbitrary $F$, a ring map $\theta:A\to\operatorname{End}(F)$ and $a\in A$, evaluate
the original natural coefficient at $X$ and lift that actual endomorphism to
the same native projective kernel sequence.

Source: derived here.
-/
def coefficientProjectiveCoefficientSequenceMap (a : A) :
    F.coefficientProjectiveKernelSequence X ⟶ F.coefficientProjectiveKernelSequence X :=
  F.coefficientProjectiveKernelSequenceMap X
    (((evaluation C D).obj X).mapEndRingHom F (θ a))

/-- **The natural coefficient retains its literal component.** For arbitrary $F$,
$\theta$ and $a\in A$, the right component of the computed native sequence map
is exactly the original natural transformation component $\theta(a)_X$.

Source: derived here.
-/
@[simp] theorem coefficientProjectiveCoefficientSequenceMap_τ₃ (a : A) :
    (F.coefficientProjectiveCoefficientSequenceMap X θ a).τ₃ = (θ a).asHom.app X := rfl

end CategoryTheory.Functor
