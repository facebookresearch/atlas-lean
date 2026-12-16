/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
public import Mathlib.CategoryTheory.Limits.MorphismProperty

/-!
# Finite limits of finite étale coverings

Over a scheme `X`, the category of finite étale coverings of `X` has finite limits, and the
inclusion into schemes over `X` preserves them: the terminal object is `𝟙 X`, and the fibre product
of coverings is the fibre product of schemes. This rests on three properties of finite étale
morphisms, stated here as named theorems: stability under base change, stability under composition
together with the identities, and cancellation.

Source: The Stacks Project, [Tag 0BN9](https://stacks.math.columbia.edu/tag/0BN9) (Lemma 58.5.2,
finite limits) and [Tag 0BNA](https://stacks.math.columbia.edu/tag/0BNA) (Remark 58.5.3, item 2,
the functor to schemes over `X` commutes with finite limits).
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

/-- Finite étale morphisms of schemes are stable under base change.
Named form of the instance fact, for local use with `have` or `haveI`. -/
theorem finiteEtale_isStableUnderBaseChange :
    (finiteEtale : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

/-- Finite étale morphisms of schemes contain the identities and are stable under composition.
Named form of the instance fact, for local use with `have` or `haveI`. -/
theorem finiteEtale_isMultiplicative :
    (finiteEtale : MorphismProperty Scheme.{u}).IsMultiplicative :=
  MorphismProperty.IsMultiplicative.inf

/-- Cancellation for finite étale morphisms: if `g` and `f ≫ g` are finite étale, so is `f`. -/
theorem finiteEtale_hasOfPostcompProperty :
    (finiteEtale : MorphismProperty Scheme.{u}).HasOfPostcompProperty finiteEtale where
  of_postcomp f g hg hfg := by
    have : IsFinite g := hg.1
    have : Etale g := hg.2
    have : IsFinite (f ≫ g) := hfg.1
    have : Etale (f ≫ g) := hfg.2
    exact ⟨IsFinite.of_comp f g, Etale.of_comp f g⟩

namespace FiniteEtaleOver

/-- **Finite limits of finite étale coverings.** The category of finite étale coverings of `X`
has finite limits, and the inclusion into schemes over `X` preserves them. -/
theorem finiteLimits (X : Scheme.{u}) :
    HasFiniteLimits (FiniteEtaleOver X) ∧
      PreservesFiniteLimits (MorphismProperty.Over.forget finiteEtale ⊤ X) := by
  have := finiteEtale_isStableUnderBaseChange.{u}
  have := finiteEtale_isMultiplicative.{u}
  have := finiteEtale_hasOfPostcompProperty.{u}
  exact ⟨MorphismProperty.Over.hasFiniteLimits finiteEtale X, inferInstance⟩

end FiniteEtaleOver

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
