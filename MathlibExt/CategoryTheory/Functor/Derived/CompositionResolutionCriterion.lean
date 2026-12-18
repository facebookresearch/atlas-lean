/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.CompositionResolutionModels
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# An original replacement-map criterion for the native derived comparison

Retain $T_{ij}=L_jF_{ij}$, their native total right derived functors $R_{ij}$,
and $e:F_{23}F_{12}\cong F_{13}$. Let $\Phi:A\to C_1$ and $\Psi:B\to C_2$
be actual right derivability structures. Assume $\Phi$ derives $T_{12},T_{13}$
and $\Psi$ derives $T_{23}$. Their existing structural theorem earns the
isomorphisms $c_{12}(u),c_{13}(u),c_{23}(v)$ for the specified replacements
$u:K\to\Phi(I)$ and $v:F_{12}\Phi(I)\to\Psi(J)$.

The original model equation then says that $\kappa_{L_1K}$ is invertible
exactly when $T_{23}(v)$ is invertible. The same criterion holds after any
reader $H:D_3\to E$. Reader exactness or faithfulness is not required.

Native HasRightDerivedFunctor instances below are the existence witnesses
for the canonical functors. They already follow from the stated structural
derivability via the existing pointwise-to-total bridge; no comparison
isomorphism or preservation outcome is included in these witnesses.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

private theorem isIso_iff_of_model_square {C : Type*} [Category* C]
    {X Y X' Y' : C} (a : X ≅ X') (b : Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : a.hom ≫ g = f ≫ b.hom) :
    IsIso g ↔ IsIso f := by
  have hg : g = a.inv ≫ f ≫ b.hom := by
    calc
      _ = (a.inv ≫ a.hom) ≫ g := by rw [a.inv_hom_id, Category.id_comp]
      _ = a.inv ≫ (a.hom ≫ g) := Category.assoc _ _ _
      _ = _ := congrArg (fun k => a.inv ≫ k) h
  have hf : f = a.hom ≫ g ≫ b.inv := by
    calc
      _ = (f ≫ b.hom) ≫ b.inv := by
        rw [Category.assoc, b.hom_inv_id, Category.comp_id]
      _ = (a.hom ≫ g) ≫ b.inv := congrArg (fun k => k ≫ b.inv) h.symm
      _ = _ := Category.assoc _ _ _
  constructor
  · intro hg'
    letI := hg'
    rw [hf]
    infer_instance
  · intro hf'
    letI := hf'
    rw [hg]
    infer_instance

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ z₁ w₂ z₂ w₃ z₃ uA vA uB vB uE vE

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {C₃ : Type u₃} [Category.{v₃} C₃]
  {D₁ : Type w₁} [Category.{z₁} D₁]
  {D₂ : Type w₂} [Category.{z₂} D₂] {D₃ : Type w₃} [Category.{z₃} D₃]
  {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {E : Type uE} [Category.{vE} E]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃} {F₁₃ : C₁ ⥤ C₃}
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  (W₂ : MorphismProperty C₂) [L₂.IsLocalization W₂]
  [(F₁₂ ⋙ L₂).HasRightDerivedFunctor W₁]
  [(F₁₃ ⋙ L₃).HasRightDerivedFunctor W₁]
  [(F₂₃ ⋙ L₃).HasRightDerivedFunctor W₂]
  {W_A : MorphismProperty A} {W_B : MorphismProperty B}
  (Φ : LocalizerMorphism W_A W₁) [Φ.IsRightDerivabilityStructure]
  (Ψ : LocalizerMorphism W_B W₂) [Ψ.IsRightDerivabilityStructure]
  (h₁₂ : Φ.Derives (F₁₂ ⋙ L₂)) (h₁₃ : Φ.Derives (F₁₃ ⋙ L₃))
  (h₂₃ : Ψ.Derives (F₂₃ ⋙ L₃)) (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)

/-- **Every reader detects the comparison obstruction on the original second replacement.**
For $u:K\to\Phi(I)$ in $W_1$, $v:F_{12}\Phi(I)\to\Psi(J)$ in $W_2$,
and any $H:D_3\to E$,
$$
H(\kappa_{L_1K})\text{ is invertible}
 \quad\Longleftrightarrow\quad H(T_{23}(v))\text{ is invertible}.
$$
Structural derivability earns the three resolution-comparison isomorphisms.
The original identification $e$ is an isomorphism, so the model equation
leaves precisely the original outer-functor map as the obstruction.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_reader_isIso_iff
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) (H : D₃ ⥤ E) :
    IsIso (H.map ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
      ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)).app (L₁.obj K))) ↔
      IsIso (H.map ((F₂₃ ⋙ L₃).map v)) := by
  let R₂₃ := (F₂₃ ⋙ L₃).totalRightDerived L₂ W₂
  let κ := natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
    ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
    ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
    ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)
  let c₁₂ := totalRightDerivedResolutionComparison (F₁₂ ⋙ L₂) L₁ W₁ u hu
  let c₁₃ := totalRightDerivedResolutionComparison (F₁₃ ⋙ L₃) L₁ W₁ u hu
  let c₂₃ := totalRightDerivedResolutionComparison (F₂₃ ⋙ L₃) L₂ W₂ v hv
  letI : IsIso c₁₂ :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ (F₁₂ ⋙ L₂) L₁ h₁₂ I u hu
  letI : IsIso c₁₃ :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Φ (F₁₃ ⋙ L₃) L₁ h₁₃ I u hu
  letI : IsIso c₂₃ :=
    isIso_totalRightDerivedResolutionComparison_of_rightDerivability Ψ (F₂₃ ⋙ L₃) L₂ h₂₃ J v hv
  let a := asIso c₁₃
  let b := asIso c₂₃ ≪≫ R₂₃.mapIso (asIso c₁₂)
  let m := totalRightDerivedCompositionModelMap L₃ e v
  have hs : a.hom ≫ κ.app (L₁.obj K) = m ≫ b.hom := by
    simpa only [Category.assoc] using
      totalRightDerivedCompositionModelMap_comparison L₃ e L₁ L₂ W₁ W₂ u hu v hv
  have hsH : (H.mapIso a).hom ≫ H.map (κ.app (L₁.obj K)) =
      H.map m ≫ (H.mapIso b).hom := by
    simpa only [H.map_comp] using congrArg H.map hs
  have hi := isIso_iff_of_model_square (H.mapIso a) (H.mapIso b) _ _ hsH
  let a' := H.mapIso (L₃.mapIso (e.symm.app (Φ.functor.obj I)))
  have hm : m = (L₃.mapIso (e.symm.app (Φ.functor.obj I))).hom ≫ (F₂₃ ⋙ L₃).map v := by
    change L₃.map (e.inv.app (Φ.functor.obj I) ≫ F₂₃.map v) =
      L₃.map (e.inv.app (Φ.functor.obj I)) ≫ L₃.map (F₂₃.map v)
    exact L₃.map_comp _ _
  have hmH : a'.hom ≫ H.map ((F₂₃ ⋙ L₃).map v) = H.map m ≫ (Iso.refl _).hom := by
    change H.map ((L₃.mapIso (e.symm.app (Φ.functor.obj I))).hom) ≫
        H.map ((F₂₃ ⋙ L₃).map v) = H.map m ≫ 𝟙 _
    rw [← H.map_comp, ← hm, Category.comp_id]
  exact hi.trans (isIso_iff_of_model_square a' (Iso.refl _) _ _ hmH).symm

/-- **The native comparison is invertible exactly when the original second replacement survives.**
With the stated structural derivability and actual replacements,
$\kappa_{L_1K}$ is invertible if and only if $T_{23}(v)$ is invertible.
This intrinsic form is the reader criterion for the identity reader.

Source: derived here. -/
theorem totalRightDerivedCompositionModelMap_isIso_iff
    (I : A) (J : B) {K : C₁} (u : K ⟶ Φ.functor.obj I) (hu : W₁ u)
    (v : F₁₂.obj (Φ.functor.obj I) ⟶ Ψ.functor.obj J) (hv : W₂ v) :
    IsIso ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁
      ((F₁₂ ⋙ L₂).totalRightDerivedUnit L₁ W₁)
      ((F₂₃ ⋙ L₃).totalRightDerivedUnit L₂ W₂)
      ((F₁₃ ⋙ L₃).totalRightDerivedUnit L₁ W₁)).app (L₁.obj K)) ↔
      IsIso ((F₂₃ ⋙ L₃).map v) := by
  exact totalRightDerivedCompositionModelMap_reader_isIso_iff
    L₁ L₂ L₃ W₁ W₂ Φ Ψ h₁₂ h₁₃ h₂₃ e I J u hu v hv (𝟭 D₃)

end CategoryTheory.Functor
