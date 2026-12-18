/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderTargetCoefficientRecovery
public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderGlobalModelCriterion

/-!
# Original adapted coefficient components earn global derived isomorphisms

For an original target coefficient transformation $\theta:T'\to T''$,
invertibility of its original components on the target adapted image earns
invertibility of the whole native derived coefficient transformation.
The original adapted units are isomorphisms, and the target adapted image is
essentially surjective after localization.

An arbitrary further reader $P$ may instead make those original components
invertible after reading. The same original-unit argument then earns the
postread derived isomorphism. No global original coefficient isomorphism,
reader faithfulness or exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA' vA' uC' vC' uD' vD' uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A' : Type uA'} [Category.{vA'} A']
  {C' : Type uC'} [Category.{vC'} C'] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] {Z : Type uZ} [Category.{vZ} Z]
  {W_A' : MorphismProperty A'} {W' : MorphismProperty C'}
  (L' : C' ⥤ D') [L'.IsLocalization W']
  (T' T'' : C' ⥤ E') [T'.HasRightDerivedFunctor W'] [T''.HasRightDerivedFunctor W']
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'') (θ : T' ⟶ T'')

include h' h'' in
/-- **Original adapted coefficient isomorphisms earn the actual global native derived isomorphism.**
If $\theta_{\Phi'J}$ is invertible for every $J$, the native derived map
$R\theta$ is an isomorphism. Both original adapted units are earned isomorphisms;
their original coefficient square and native essential surjectivity prove the result.

Source: derived here. -/
theorem nativeRightDerivedTargetCoefficient_isIso_of_adapted
    (hθ : ∀ J : A', IsIso (θ.app (Φ'.functor.obj J))) :
    IsIso (rightDerivedNatTrans (T'.totalRightDerived L' W') (T''.totalRightDerived L' W')
      (T'.totalRightDerivedUnit L' W') (T''.totalRightDerivedUnit L' W') W' θ) := by
  let ρ := rightDerivedNatTrans (T'.totalRightDerived L' W') (T''.totalRightDerived L' W')
    (T'.totalRightDerivedUnit L' W') (T''.totalRightDerivedUnit L' W') W' θ
  apply (Φ'.isIso_iff_of_hasRightResolutions L' ρ).2
  intro J
  letI : IsIso (θ.app (Φ'.functor.obj J)) := hθ J
  letI : IsIso ((T'.totalRightDerivedUnit L' W').app (Φ'.functor.obj J)) :=
    h'.isIso_of_isRightDerivedFunctor (T'.totalRightDerivedUnit L' W') J
  letI : IsIso ((T''.totalRightDerivedUnit L' W').app (Φ'.functor.obj J)) :=
    h''.isIso_of_isRightDerivedFunctor (T''.totalRightDerivedUnit L' W') J
  have hs := rightDerivedNatTrans_app (T'.totalRightDerived L' W')
    (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
    (T''.totalRightDerivedUnit L' W') W' θ (Φ'.functor.obj J)
  have hi : IsIso ((T'.totalRightDerivedUnit L' W').app (Φ'.functor.obj J) ≫
      ρ.app (L'.obj (Φ'.functor.obj J))) := by
    rw [hs]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hi

include h' h'' in
/-- **Invertible adapted values after a further reader earn the postread derived isomorphism.**
For $P:E'\to Z$, if every $P(\theta_{\Phi'J})$ is an isomorphism, then
$P(R\theta)$ is an isomorphism. The actual original unit square remains after
the reader, and the original adapted unit isomorphisms are preserved by any functor.

Source: derived here. -/
theorem nativeRightDerivedTargetCoefficient_postreader_isIso_of_adapted
    (P : E' ⥤ Z) (hθ : ∀ J : A', IsIso (P.map (θ.app (Φ'.functor.obj J)))) :
    IsIso (whiskerRight (rightDerivedNatTrans (T'.totalRightDerived L' W')
      (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
      (T''.totalRightDerivedUnit L' W') W' θ) P) := by
  let ρ := rightDerivedNatTrans (T'.totalRightDerived L' W') (T''.totalRightDerived L' W')
    (T'.totalRightDerivedUnit L' W') (T''.totalRightDerivedUnit L' W') W' θ
  apply (Φ'.isIso_iff_of_hasRightResolutions L' (whiskerRight ρ P)).2
  intro J
  letI : IsIso (P.map (θ.app (Φ'.functor.obj J))) := hθ J
  letI : IsIso ((T'.totalRightDerivedUnit L' W').app (Φ'.functor.obj J)) :=
    h'.isIso_of_isRightDerivedFunctor (T'.totalRightDerivedUnit L' W') J
  letI : IsIso ((T''.totalRightDerivedUnit L' W').app (Φ'.functor.obj J)) :=
    h''.isIso_of_isRightDerivedFunctor (T''.totalRightDerivedUnit L' W') J
  have hs := congrArg P.map (rightDerivedNatTrans_app (T'.totalRightDerived L' W')
    (T''.totalRightDerived L' W') (T'.totalRightDerivedUnit L' W')
    (T''.totalRightDerivedUnit L' W') W' θ (Φ'.functor.obj J))
  simp only [P.map_comp] at hs
  have hi : IsIso (P.map ((T'.totalRightDerivedUnit L' W').app (Φ'.functor.obj J)) ≫
      P.map (ρ.app (L'.obj (Φ'.functor.obj J)))) := by
    rw [hs]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hi

end CategoryTheory.Functor
