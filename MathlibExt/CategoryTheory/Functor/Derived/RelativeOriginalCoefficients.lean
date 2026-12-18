/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalUnits

/-!
# Original coefficients and identity for the relative derived map

Retain the changing-localizer data $\Gamma,L,L',B,\omega$, source reader $H$
and original units $\alpha,\alpha'$. The relative map $\delta_\mu$ is the native
descent of the actual coefficient $\mu:HT\to T'\Gamma$.
Changing the target coefficient by $\theta:T'\to T''$ changes the relative
map by the native derived map $R\theta$ after $B$.

The identity localization square and identity coefficient give the actual
unitors between $RF\,1$ and $1\,RF$. The statement retains those endpoints;
independently chosen localization lifts are not identified by definition.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A : MorphismProperty A}
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  {T : C ⥤ E} {T' T'' : C' ⥤ E'} (H : E ⥤ E')
  {RF : D ⥤ E} {RF' RF'' : D' ⥤ E'}
  (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
  (α' : T' ⟶ L' ⋙ RF') [RF'.IsRightDerivedFunctor α' W']
  (α'' : T'' ⟶ L' ⋙ RF'') [RF''.IsRightDerivedFunctor α'' W']
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)

/-- **The actual relative map respects native target-coefficient changes.**
For $\mu:HT\to T'\Gamma$ and $\theta:T'\to T''$, write $R\theta$ for
the native target derived map. Then
$(R\theta)B\circ\delta_\mu=\delta_{\theta\Gamma\circ\mu}$.
The original coefficient, unit and localization square determine both sides.

Source: derived here. -/
theorem relativeRightDerivedMap_coefficient_naturality
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') (θ : T' ⟶ T'') :
    relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α ≫
        whiskerLeft B (rightDerivedNatTrans RF' RF'' α' α'' W' θ) =
      relativeRightDerivedMap Γ L L' B ω H α'' (μ ≫ whiskerLeft Γ.functor θ) Φ h α := by
  letI : (RF ⋙ H).IsRightDerivedFunctor
      (whiskerRight α H ≫ (Functor.associator L RF H).hom) W :=
    isRightDerivedFunctor_original_postreader (L := L) (H := H) (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ H).rightDerived_ext
    (whiskerRight α H ≫ (Functor.associator L RF H).hom) W (B ⋙ RF'')
  ext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id]
  let ρ := rightDerivedNatTrans RF' RF'' α' α'' W' θ
  have hμ := relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α X
  have hμθ := relativeRightDerivedMap_original_unit Γ L L' B ω H α''
    (μ ≫ whiskerLeft Γ.functor θ) Φ h α X
  change H.map (α.app X) ≫
      ((relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app (L.obj X) ≫
        ρ.app (B.obj (L.obj X))) =
    H.map (α.app X) ≫
      (relativeRightDerivedMap Γ L L' B ω H α''
        (μ ≫ whiskerLeft Γ.functor θ) Φ h α).app (L.obj X)
  calc
    _ = (μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) ≫
        ρ.app (B.obj (L.obj X)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => f ≫ ρ.app (B.obj (L.obj X))) hμ
    _ = μ.app X ≫ α'.app (Γ.functor.obj X) ≫
        (ρ.app (L'.obj (Γ.functor.obj X)) ≫ RF''.map (ω.inv.app X)) := by
      simpa only [Category.assoc] using congrArg
        (fun f => μ.app X ≫ α'.app (Γ.functor.obj X) ≫ f)
        (ρ.naturality (ω.inv.app X))
    _ = μ.app X ≫ (θ.app (Γ.functor.obj X) ≫ α''.app (Γ.functor.obj X)) ≫
        RF''.map (ω.inv.app X) := by
      simpa only [Category.assoc] using congrArg
        (fun f => μ.app X ≫ f ≫ RF''.map (ω.inv.app X))
        (rightDerivedNatTrans_app RF' RF'' α' α'' W' θ (Γ.functor.obj X))
    _ = _ := by
      simpa only [NatTrans.comp_app, whiskerLeft_app, Category.assoc] using hμθ.symm

/-- **The relative map respects actual changes of the original source coefficient.**
For $\theta:T_0\to T$ and $\mu:HT\to T'\Gamma$, the map for
$\mu\circ H\theta$ is $\delta_\mu\circ H(R\theta)$.
The native derived coefficient map and the original source units prove this equality.
Both original source functors retain their structural derivability witnesses.

Source: derived here. -/
theorem relativeRightDerivedMap_source_naturality
    {T₀ : C ⥤ E} {RF₀ : D ⥤ E} (α₀ : T₀ ⟶ L ⋙ RF₀)
    [RF₀.IsRightDerivedFunctor α₀ W] (h₀ : Φ.Derives T₀)
    (θ : T₀ ⟶ T) (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    whiskerRight (rightDerivedNatTrans RF₀ RF α₀ α W θ) H ≫
        relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α =
      relativeRightDerivedMap Γ L L' B ω H α'
        (whiskerRight θ H ≫ μ) Φ h₀ α₀ := by
  letI : (RF₀ ⋙ H).IsRightDerivedFunctor
      (whiskerRight α₀ H ≫ (Functor.associator L RF₀ H).hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := H) (Φ := Φ) (h := h₀) (α := α₀)
  apply (RF₀ ⋙ H).rightDerived_ext
    (whiskerRight α₀ H ≫ (Functor.associator L RF₀ H).hom) W (B ⋙ RF')
  ext X
  simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id]
  let ρ := rightDerivedNatTrans RF₀ RF α₀ α W θ
  let δ := relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α
  let δ₀ := relativeRightDerivedMap Γ L L' B ω H α' (whiskerRight θ H ≫ μ) Φ h₀ α₀
  change H.map (α₀.app X) ≫ (H.map (ρ.app (L.obj X)) ≫ δ.app (L.obj X)) =
    H.map (α₀.app X) ≫ δ₀.app (L.obj X)
  calc
    _ = H.map (θ.app X ≫ α.app X) ≫ δ.app (L.obj X) := by
      simpa only [H.map_comp, Category.assoc] using congrArg
        (fun f => H.map f ≫ δ.app (L.obj X))
        (rightDerivedNatTrans_app RF₀ RF α₀ α W θ X)
    _ = H.map (θ.app X) ≫
        (μ.app X ≫ α'.app (Γ.functor.obj X) ≫ RF'.map (ω.inv.app X)) := by
      simpa only [H.map_comp, Category.assoc] using congrArg
        (fun f => H.map (θ.app X) ≫ f)
        (relativeRightDerivedMap_original_unit Γ L L' B ω H α' μ Φ h α X)
    _ = _ := by
      simpa only [NatTrans.comp_app, whiskerRight_app, Category.assoc] using
        (relativeRightDerivedMap_original_unit Γ L L' B ω H α'
          (whiskerRight θ H ≫ μ) Φ h₀ α₀ X).symm

/-- **An original source coefficient isomorphism preserves the relative-map obstruction.**
If $\theta:T_0\cong T$, then the map for $\mu\circ H\theta$ is invertible
at $Y$ exactly when the map for $\mu$ is invertible there. The native derived
isomorphism of $\theta$ supplies the cancellable source factor; no comparison
isomorphism or exactness assumption on $H$ is added.

Source: derived here. -/
theorem relativeRightDerivedMap_sourceIso_isIso_iff
    {T₀ : C ⥤ E} {RF₀ : D ⥤ E} (α₀ : T₀ ⟶ L ⋙ RF₀)
    [RF₀.IsRightDerivedFunctor α₀ W] (h₀ : Φ.Derives T₀)
    (θ : T₀ ≅ T) (μ : T ⋙ H ⟶ Γ.functor ⋙ T') (Y : D) :
    IsIso ((relativeRightDerivedMap Γ L L' B ω H α'
      (whiskerRight θ.hom H ≫ μ) Φ h₀ α₀).app Y) ↔
      IsIso ((relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app Y) := by
  let ρ := rightDerivedNatIso RF₀ RF α₀ α W θ
  letI : IsIso (rightDerivedNatTrans RF₀ RF α₀ α W θ.hom) := ρ.isIso_hom
  have hf := congrArg (fun η => η.app Y)
    (relativeRightDerivedMap_source_naturality Γ L L' B ω H α α' Φ h
      α₀ h₀ θ.hom μ)
  simp only [NatTrans.comp_app, whiskerRight_app] at hf
  rw [← hf]
  exact isIso_comp_left_iff _ _

/-- **An original target coefficient isomorphism preserves the relative-map obstruction.**
For $\theta:T'\cong T''$, the relative map for $\theta\Gamma\circ\mu$
is invertible at $Y$ exactly when the original relative map is invertible.
The native target derived isomorphism is the actual cancellable right factor.

Source: derived here. -/
theorem relativeRightDerivedMap_targetIso_isIso_iff
    (θ : T' ≅ T'') (μ : T ⋙ H ⟶ Γ.functor ⋙ T') (Y : D) :
    IsIso ((relativeRightDerivedMap Γ L L' B ω H α''
      (μ ≫ whiskerLeft Γ.functor θ.hom) Φ h α).app Y) ↔
      IsIso ((relativeRightDerivedMap Γ L L' B ω H α' μ Φ h α).app Y) := by
  let ρ := rightDerivedNatIso RF' RF'' α' α'' W' θ
  letI : IsIso (rightDerivedNatTrans RF' RF'' α' α'' W' θ.hom) := ρ.isIso_hom
  have hf := congrArg (fun η => η.app Y)
    (relativeRightDerivedMap_coefficient_naturality Γ L L' B ω H α α' α'' Φ h μ θ.hom)
  simp only [NatTrans.comp_app, whiskerLeft_app] at hf
  rw [← hf]
  exact isIso_comp_right_iff _ _

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E]
  {W : MorphismProperty C} {W_A : MorphismProperty A}
  (L : C ⥤ D) [L.IsLocalization W] {T : C ⥤ E} {RF : D ⥤ E}
  (α : T ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)

/-- **The identity relative coefficient gives the actual native unitors.**
Use the identity localizer, $B=1_D$, $H=1_E$, the localization square
$L1_D\cong1_CL$ and coefficient $T1_E\to1_CT$ formed from native unitors.
The relative derived map is exactly the corresponding map
$RF1_E\to RF\to1_DRF$. The independently typed functor endpoints remain explicit.

Source: derived here. -/
theorem relativeRightDerivedMap_identity :
    relativeRightDerivedMap (LocalizerMorphism.id W) L L (𝟭 D)
        ((Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm) (𝟭 E) α
        ((Functor.rightUnitor T).hom ≫ (Functor.leftUnitor T).inv) Φ h α =
      (Functor.rightUnitor RF).hom ≫ (Functor.leftUnitor RF).inv := by
  letI : (RF ⋙ 𝟭 E).IsRightDerivedFunctor
      (whiskerRight α (𝟭 E) ≫ (Functor.associator L RF (𝟭 E)).hom) W :=
    isRightDerivedFunctor_original_postreader
      (L := L) (H := 𝟭 E) (Φ := Φ) (h := h) (α := α)
  apply (RF ⋙ 𝟭 E).rightDerived_ext
    (whiskerRight α (𝟭 E) ≫ (Functor.associator L RF (𝟭 E)).hom) W (𝟭 D ⋙ RF)
  ext X
  have hs := relativeRightDerivedMap_original_unit (LocalizerMorphism.id W) L L (𝟭 D)
    ((Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm) (𝟭 E) α
    ((Functor.rightUnitor T).hom ≫ (Functor.leftUnitor T).inv) Φ h α X
  simpa [Functor.rightUnitor, Functor.leftUnitor] using hs

end CategoryTheory.Functor
