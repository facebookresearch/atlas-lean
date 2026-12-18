/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeResolutionModels

/-!
# Fixed-reader coefficients and original localized target refinements

Two original target refinements $v,v':\Gamma I\to\Phi'J$ can have the same
literal localized map even when the original coefficient functor is not asserted
to identify their raw images. The actual relative forward models then agree.
The fixed original coefficient $\mu:H\circ T\to T'\circ\Gamma$ has equal
model values $T'(v)\circ\mu_I$ and $T'(v')\circ\mu_I$.

The original relative derived-map equation and the structurally earned target
forward model isomorphism prove this equality. Neither raw target coefficient
faithfulness nor exactness of the fixed reader is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T' : C' ⥤ E') [T'.HasRightDerivedFunctor W']

/-- **Literal localized equality of two original target maps gives equal relative forward models.**
For $v,v':\Gamma I\to J$ in $W'$ with $L'v=L'v'$, the two $d_{u,v}$
are equal. The original forward comparison depends on the inverse localized map,
and all other original factors of the relative model remain fixed.

Source: derived here. -/
theorem relativeTargetResolutionComparison_eq_of_target_localization_eq
    {K I : C} {J : C'} (u : K ⟶ I) (hu : W u)
    (v v' : Γ.functor.obj I ⟶ J) (hv : W' v) (hv' : W' v')
    (hvv : L'.map v = L'.map v') :
    relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu v hv =
      relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
        (B := B) (ω := ω) (T' := T') u hu v' hv' := by
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  letI : IsIso (L'.map v) := Localization.inverts L' W' v hv
  letI : IsIso (L'.map v') := Localization.inverts L' W' v' hv'
  have hinv : inv (L'.map v) = inv (L'.map v') := by rw [hvv]
  have hc : totalRightDerivedResolutionComparison T' L' W' v hv =
      totalRightDerivedResolutionComparison T' L' W' v' hv' := by
    change (T'.totalRightDerivedUnit L' W').app J ≫
        (T'.totalRightDerived L' W').map (inv (L'.map v)) =
      (T'.totalRightDerivedUnit L' W').app J ≫
        (T'.totalRightDerived L' W').map (inv (L'.map v'))
    rw [hinv]
  unfold relativeTargetResolutionComparison
  rw [hc]

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {E : Type uE} [Category.{vE} E]
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'}
  (T : C ⥤ E) [T.HasRightDerivedFunctor W] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (μ : T ⋙ H ⟶ Γ.functor ⋙ T')

include h h' in
/-- **The fixed-reader original model coefficient is invariant under localized target refinements.**
If $L'v=L'v'$ for the two actual refinements to $\Phi'J$, then
$T'(v)\circ\mu_I=T'(v')\circ\mu_I$.
The original relative derived-map reader and the earned forward target model
give cancellation; equality of the raw maps $T'(v),T'(v')$ is not a premise.

Source: derived here. -/
theorem fixedReaderOriginalModelCoefficient_eq_of_target_localization_eq
    {K I : C} (J : A') (u : K ⟶ I) (hu : W u)
    (v v' : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) (hv' : W' v')
    (hvv : L'.map v = L'.map v') :
    μ.app I ≫ T'.map v = μ.app I ≫ T'.map v' := by
  let d := relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') u hu v hv
  letI : IsIso d := isIso_relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
    (B := B) (ω := ω) (T' := T') (Φ' := Φ') (h' := h') J u hu v hv
  have hd := relativeTargetResolutionComparison_eq_of_target_localization_eq
    Γ L L' B ω T' u hu v v' hv hv' hvv
  have hm := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu v hv
  have hm' := relativeRightDerivedMap_resolution_reader Γ L L' B ω T T' H Φ h μ u hu v' hv'
  apply (cancel_mono d).1
  exact hm.symm.trans (hm'.trans (by rw [hd]))

end CategoryTheory.Functor
