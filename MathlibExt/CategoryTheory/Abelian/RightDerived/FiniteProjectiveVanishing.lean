/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AdditiveComparison
public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveObjectVanishing
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# A native right-derived generator criterion

The actual native right-derived functor of an additive functor is additive
by its injective-resolution comparison. Object vanishing on every finite
projective module is therefore detected on the small regular generator.

The ring is arbitrary. Its smallness in the carrier universe supplies the
native module-category injective resolutions. No projective coefficient is
silently treated as injective, and no positive-degree vanishing or zeroth
identification is asserted without its own actual native proof.

The general coefficient and object support APIs apply directly to these
native functor families. This file does not duplicate their bound, support
or exact-degree factories.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uR vM uE vE

namespace CategoryTheory.FunctorFamily

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Native right-derived vanishing is a generator test.** In degree
\(n\), vanishing of \(R^nF(M)\) on every finite projective \(M\) is equivalent
to vanishing of \(R^nF(\operatorname{Shrink}R)\).

**Hypotheses.** \(R\) is an arbitrary ring small in the carrier universe,
\(E\) is abelian, and \(F\) is additive. The actual native derived factory,
its injective resolutions and all finite projective coefficients are retained.
No exactness hypothesis or expected derived isomorphism is added.

Source: derived here. -/
theorem rightDerived_isZero_on_finite_projectives_iff
    (F : ModuleCat.{vM} R ⥤ E) [F.Additive] (n : ℕ) :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
      IsZero ((F.rightDerived n).obj M)) ↔
      IsZero ((F.rightDerived n).obj (ModuleCat.of R (Shrink.{vM} R))) := by
  exact Functor.isZero_obj_on_finite_projectives_iff (F.rightDerived n)

end CategoryTheory.FunctorFamily
