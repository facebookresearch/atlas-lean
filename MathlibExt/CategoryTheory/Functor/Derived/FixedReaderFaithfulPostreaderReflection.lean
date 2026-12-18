/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderFurtherReaderRecovery

/-!
# Faithful further readers of original fixed-reader coefficient maps

A faithful reader $P:E'\to Z$ reflects the original relative derived-map
equality from its postread equality. This uses ordinary native functor
faithfulness on the actual comparison components, rather than assuming a
reflection outcome for tensoring or derived comparisons.

The postread native-resolution values therefore detect the original relative
comparison exactly in this faithful-reader case. No exactness or global
K-injective existence is assumed. Nonflat tensor examples below retain the
separate nonfaithful boundary instead of using this hypothesis silently.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {Z : Type uZ} [Category.{vZ} Z]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (P : E' ⥤ Z) [P.Faithful]

/-- **Actual faithful-reader postcomparison equality reflects original relative-map equality.**
The two native original-unit comparisons are equal iff their right-whiskered
images under $P$ are equal. The forward direction is functoriality and the
reverse direction is native faithfulness at every actual comparison component.

Source: derived here. -/
theorem fixedReaderFaithfulPostreader_reflects_relativeDerived_eq
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    whiskerRight (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W)) P =
      whiskerRight (relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
        Φ h (T.totalRightDerivedUnit L W)) P ↔
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
        relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
          Φ h (T.totalRightDerivedUnit L W) := by
  constructor
  · intro heq
    apply NatTrans.ext
    intro X
    apply P.map_injective
    exact congrArg (fun a => a.app X) heq
  · intro heq
    exact congrArg (fun a => whiskerRight a P) heq

include h' in
/-- **Postread original-resolution values detect the original comparison for a faithful reader.**
Equality of all actual $P(T'(R.w)\circ\mu_{\Phi I})$ and
$P(T'(R.w)\circ\nu_{\Phi I})$ is equivalent to the original relative-map
equality. The hypothesis is native faithfulness of $P$, not a supplied
derived reflection statement or an assertion that a nonflat tensor reader is faithful.

Source: derived here. -/
theorem fixedReaderFaithfulPostreader_eq_iff_originalComparison
    (μ ν : T ⋙ H ⟶ Γ.functor ⋙ T') :
    (∀ (I : A) (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))),
      P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w) =
        P.map (ν.app (Φ.functor.obj I) ≫ T'.map R.w)) ↔
      relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') μ
        Φ h (T.totalRightDerivedUnit L W) =
        relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W') ν
          Φ h (T.totalRightDerivedUnit L W) := by
  exact (fixedReaderFurtherReader_eq_iff_nativeResolutionValues
    Γ L L' B ω T T' H Φ h Φ' h' μ ν P).symm.trans
      (fixedReaderFaithfulPostreader_reflects_relativeDerived_eq Γ L L' B ω T T' H Φ h P μ ν)

end CategoryTheory.Functor
