/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficients
public import MathlibExt.CategoryTheory.MorphismProperty.ZeroLimits
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureZeroRetracts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Vanishing and equality of finite-projective coefficient maps

For additive functors \(F,G:R\text{-Mod}\to E\), a natural coefficient
map \(\alpha:F\Rightarrow G\) vanishes on all finite projective modules
exactly when its component on the small regular generator vanishes. This
uses the already constructed finite-free surjection and projective section,
and the zero property's actual finite-cone and arrow-retract stability.

Applying the criterion to \(\alpha-\beta\) detects equality of two actual
coefficient transformations. The result concerns finite projective objects;
it does not claim equality on arbitrary modules or require scalar linearity
of the coefficient functors over a noncommutative ring.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uR vM uE vE

namespace CategoryTheory.NatTrans

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

local instance eqZeroRetracts :
    (fun {X Y : E} (f : X ⟶ Y) => f = 0).IsStableUnderRetracts :=
  FunctorFamily.zeroMorphisms_isStableUnderRetracts (D := E)

/-- **A zero generator component gives zero finite-projective components.**
If \(\alpha_{\operatorname{Shrink}R}=0\), then \(\alpha_M=0\) for every
finitely generated projective \(R\)-module \(M\).

**Hypotheses.** \(R\) is an arbitrary ring small in the carrier universe,
\(E\) is preadditive, and \(F,G\) are additive. No commutativity, exactness,
or assumed finite-free retract is required.

Source: derived here. -/
theorem zero_app_of_finite_projective
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) = 0) : α.app M = 0 := by
  exact property_app_of_finite_projective
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α M hR

/-- **Vanishing on all finite projectives is generator vanishing.** The
condition \(\forall M\text{ finite projective},\ \alpha_M=0\) is equivalent
to \(\alpha_{\operatorname{Shrink}R}=0\).

**Hypotheses.** \(R\) is a ring small in the carrier universe, \(E\) is
preadditive, and both coefficient functors are additive. The quantifier
includes rank zero and retains the actual naturality squares.

Source: derived here. -/
theorem zero_app_on_finite_projectives_iff
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α : F ⟶ G) :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M → α.app M = 0) ↔
      α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  exact property_app_on_finite_projectives_iff
    (fun {X Y : E} (f : X ⟶ Y) => f = 0) F G α

/-- **Generator equality determines finite-projective coefficient equality.**
From \(\alpha_{\operatorname{Shrink}R}=\beta_{\operatorname{Shrink}R}\), one
obtains \(\alpha_M=\beta_M\) on every finite projective module.

**Hypotheses.** \(F,G\) are additive functors to a preadditive category,
\(M\) is finitely generated and projective, and \(R\) is small in its carrier
universe. The proof uses the actual difference \(\alpha-\beta\).

Source: derived here. -/
theorem eq_app_of_finite_projective
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α β : F ⟶ G)
    (M : ModuleCat.{vM} R) [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) =
      β.app (ModuleCat.of R (Shrink.{vM} R))) : α.app M = β.app M := by
  have hzero : (α - β).app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
    change α.app (ModuleCat.of R (Shrink.{vM} R)) -
      β.app (ModuleCat.of R (Shrink.{vM} R)) = 0
    exact sub_eq_zero.mpr hR
  have h := zero_app_of_finite_projective F G (α - β) M hzero
  change α.app M - β.app M = 0 at h
  exact sub_eq_zero.mp h

/-- **Finite-projective equality is equivalent to generator equality.**
Two coefficient transformations agree on all finite projective modules if
and only if their components agree on the small rank-one generator.

**Hypotheses.** \(R\) is a ring small in the carrier universe; \(E\) is
preadditive; and \(F,G\) are additive. The claim is restricted to the stated
finite-projective class and does not impose a model-changing extension.

Source: derived here. -/
theorem eq_app_on_finite_projectives_iff
    (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] (α β : F ⟶ G) :
    (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
      α.app M = β.app M) ↔
      α.app (ModuleCat.of R (Shrink.{vM} R)) =
        β.app (ModuleCat.of R (Shrink.{vM} R)) := by
  have h := zero_app_on_finite_projectives_iff F G (α - β)
  change (∀ M : ModuleCat.{vM} R, Module.Finite R M → Module.Projective R M →
    α.app M - β.app M = 0) ↔
    α.app (ModuleCat.of R (Shrink.{vM} R)) -
      β.app (ModuleCat.of R (Shrink.{vM} R)) = 0 at h
  simpa only [sub_eq_zero] using h

/-- **A zero coefficient factor gives a zero composite on finite projectives.**
If \(\alpha_{\operatorname{Shrink}R}=0\), then
\((\alpha\beta)_M=0\) for every finite projective \(M\).

**Hypotheses.** The three functors are additive, \(E\) is preadditive,
\(R\) is small in the carrier universe, and \(M\) is finite projective.
The order of the actual composition \(\alpha_M\gg\beta_M\) is retained.

Source: derived here. -/
theorem comp_app_zero_of_finite_projective
    (F G H : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive] [H.Additive]
    (α : F ⟶ G) (β : G ⟶ H) (M : ModuleCat.{vM} R)
    [Module.Finite R M] [Module.Projective R M]
    (hR : α.app (ModuleCat.of R (Shrink.{vM} R)) = 0) : (α ≫ β).app M = 0 := by
  change α.app M ≫ β.app M = 0
  rw [zero_app_of_finite_projective F G α M hR, zero_comp]

end CategoryTheory.NatTrans
