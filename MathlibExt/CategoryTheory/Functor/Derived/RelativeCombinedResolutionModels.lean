/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeResolutionModels
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# The original combined target replacement in a relative model

For $u:K\to I$ in $W$ and $v:\Gamma I\to J$ in $W'$, the literal
combined target map is $v\circ\Gamma(u):\Gamma K\to J$.
The morphism of localizers and composition stability of $W'$ earn its weak-map witness.
The existing relative target forward model $d_{u,v}$ is the original target
forward comparison for this combined map, followed by $RF'(\omega_K^{-1})$.

The factorization uses the published forward comparison and naturality of the
specified localization square. It introduces no new replacement, choice functor,
or expected comparison-isomorphism premise. All category universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uC vC uC' vC' uD vD uD' vD' uE' vE'

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T' : C' ⥤ E') [T'.HasRightDerivedFunctor W']

private lemma inverse_localization_square {K I : C} (u : K ⟶ I) [IsIso (L.map u)] :
    L'.map (Γ.functor.map u) ≫ ω.inv.app I ≫ B.map (inv (L.map u)) = ω.inv.app K := by
  have hω : L'.map (Γ.functor.map u) ≫ ω.inv.app I =
      ω.inv.app K ≫ B.map (L.map u) := ω.inv.naturality u
  calc
    _ = (ω.inv.app K ≫ B.map (L.map u)) ≫ B.map (inv (L.map u)) := by
      simpa only [Category.assoc] using congrArg
        (fun m => m ≫ B.map (inv (L.map u))) hω
    _ = _ := by
      rw [Category.assoc, ← B.map_comp, IsIso.hom_inv_id, B.map_id, Category.comp_id]

/-- **The relative target model factors through the literal combined target replacement.**
For $u\in W$ and $v\in W'$, the map $w=v\circ\Gamma(u)$ lies in $W'$ and
$$d_{u,v}=RF'(\omega_K^{-1})\circ c'_w.$$
Only the published original forward comparisons and the native localization-square
naturality are used; target adaptedness is not required for this equation.

Source: derived here. -/
theorem relativeTargetResolutionComparison_eq_combined {K I : C} {J : C'}
    (u : K ⟶ I) (hu : W u) (v : Γ.functor.obj I ⟶ J) (hv : W' v) :
    relativeTargetResolutionComparison (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T' := T') u hu v hv =
      totalRightDerivedResolutionComparison T' L' W' (Γ.functor.map u ≫ v)
        (W'.comp_mem _ _ (Γ.map u hu) hv) ≫
          (T'.totalRightDerived L' W').map (ω.inv.app K) := by
  let RF' := T'.totalRightDerived L' W'
  let w := Γ.functor.map u ≫ v
  let hw : W' w := W'.comp_mem _ _ (Γ.map u hu) hv
  let c := totalRightDerivedResolutionComparison T' L' W' w hw
  letI : IsIso (L.map u) := Localization.inverts L W u hu
  have hc : totalRightDerivedResolutionComparison T' L' W' v hv =
      c ≫ RF'.map (L'.map (Γ.functor.map u)) := by
    simpa only [Functor.map_id, Category.id_comp] using
      (totalRightDerivedResolutionComparison_naturality T' L' W' w hw v hv
        (Γ.functor.map u) (𝟙 J) (by simp only [w, Category.comp_id]))
  change totalRightDerivedResolutionComparison T' L' W' v hv ≫ RF'.map (ω.inv.app I) ≫
      RF'.map (B.map (inv (L.map u))) = c ≫ RF'.map (ω.inv.app K)
  calc
    _ = (c ≫ RF'.map (L'.map (Γ.functor.map u))) ≫ RF'.map (ω.inv.app I) ≫
        RF'.map (B.map (inv (L.map u))) := by rw [hc]
    _ = c ≫ RF'.map (L'.map (Γ.functor.map u) ≫ ω.inv.app I ≫
        B.map (inv (L.map u))) := by simp only [RF'.map_comp, Category.assoc]
    _ = _ := by rw [inverse_localization_square Γ L L' B ω u]

end CategoryTheory.Functor
