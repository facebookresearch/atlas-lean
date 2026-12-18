/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.RelativeExactCoefficientModels
public import MathlibExt.CategoryTheory.Functor.Derived.RelativeCanonicalRefinement

/-!
# Native refinement maps of original coefficient rows

For a short complex of coefficient functors, its three published native
resolution transports on the literal combined replacements form an actual
morphism of original adapted coefficient rows. The published coefficient
naturality theorem supplies both short-complex squares.

The row map has the actual relative-model characteristic, and its identity
and composition laws follow from the three native transports. No new pointwise
choice factory or expected row-commutation premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA' vA' uC vC uC' vC' uD vD uD' vD' uE' vE'

namespace CategoryTheory.Functor

variable {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'} {W_A' : MorphismProperty A'}
  [W'.IsStableUnderComposition]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (S : ShortComplex (C' ⥤ E'))
  [S.X₁.HasRightDerivedFunctor W'] [S.X₂.HasRightDerivedFunctor W']
  [S.X₃.HasRightDerivedFunctor W']
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h₁ : Φ'.Derives S.X₁) (h₂ : Φ'.Derives S.X₂) (h₃ : Φ'.Derives S.X₃)

/-- **The three native combined-target transports form an actual original coefficient-row map.**
For $f:K\to K'$, each component is the published target resolution transport
on $v\circ\Gamma(u)$, $v'\circ\Gamma(u')$ and $\Gamma(f)$.
Original coefficient naturality proves both squares, so the output is a genuine
short-complex morphism between the original evaluated rows.

Source: derived here. -/
def relativeNativeCoefficientRowTransport {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K') :
    S.map ((evaluation C' E').obj (Φ'.functor.obj J)) ⟶
      S.map ((evaluation C' E').obj (Φ'.functor.obj J')) := by
  let w := Γ.functor.map u ≫ v
  let w' := Γ.functor.map u' ≫ v'
  let hw : W' w := W'.comp_mem _ _ (Γ.map u hu) hv
  let hw' : W' w' := W'.comp_mem _ _ (Γ.map u' hu') hv'
  exact ShortComplex.homMk
    (totalRightDerivedResolutionTransport Φ' S.X₁ L' h₁ J J' w hw w' hw' (Γ.functor.map f))
    (totalRightDerivedResolutionTransport Φ' S.X₂ L' h₂ J J' w hw w' hw' (Γ.functor.map f))
    (totalRightDerivedResolutionTransport Φ' S.X₃ L' h₃ J J' w hw w' hw' (Γ.functor.map f))
    (totalRightDerivedResolutionTransport_coefficient_naturality Φ' S.X₁ S.X₂ L' h₁ h₂ S.f
      J J' w hw w' hw' (Γ.functor.map f)).symm
    (totalRightDerivedResolutionTransport_coefficient_naturality Φ' S.X₂ S.X₃ L' h₂ h₃ S.g
      J J' w hw w' hw' (Γ.functor.map f)).symm

/-- **The native original coefficient-row map has the actual three-model characteristic.**
Composing it with the target model isomorphism equals the source model
isomorphism followed by the derived coefficient row's actual map on $B(Lf)$.
Each component is the earned relative forward-model reader.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_reader
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K') :
    relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f ≫
        (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃
          J' u' hu' v' hv').hom =
      (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv).hom ≫
        rightDerivedCoefficientShortComplexMap L' W' S (B.map (L.map f)) := by
  ext
  · exact relativeTarget_nativeTransport_reader Γ L L' B ω S.X₁ Φ' h₁
      J J' u hu u' hu' v hv v' hv' f
  · exact relativeTarget_nativeTransport_reader Γ L L' B ω S.X₂ Φ' h₂
      J J' u hu u' hu' v hv v' hv' f
  · exact relativeTarget_nativeTransport_reader Γ L L' B ω S.X₃ Φ' h₃
      J J' u hu u' hu' v hv v' hv' f

/-- **Identity refinement gives the identity of the actual original coefficient row.**
The three native transports use the original identical combined replacement
and the identity source map. The coefficient-row identity follows componentwise.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_id {K I : C} (J : A')
    (u : K ⟶ I) (hu : W u) (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v) :
    relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J u hu u hu v hv v hv (𝟙 K) = 𝟙 _ := by
  ext
  · simpa only [Γ.functor.map_id] using
      (totalRightDerivedResolutionTransport_id Φ' S.X₁ L' h₁ J
        (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv))
  · simpa only [Γ.functor.map_id] using
      (totalRightDerivedResolutionTransport_id Φ' S.X₂ L' h₂ J
        (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv))
  · simpa only [Γ.functor.map_id] using
      (totalRightDerivedResolutionTransport_id Φ' S.X₃ L' h₃ J
        (Γ.functor.map u ≫ v) (W'.comp_mem _ _ (Γ.map u hu) hv))

/-- **Composition of refinements is the composition of actual original coefficient-row maps.**
For $f:K_0\to K_1$ and $g:K_1\to K_2$, use the three specified original
replacement pairs. The native transport composition laws retain the literal
source composite $g\circ f$ and give the coefficient-row composition law.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_comp
    {K₀ K₁ K₂ I₀ I₁ I₂ : C} (J₀ J₁ J₂ : A')
    (u₀ : K₀ ⟶ I₀) (hu₀ : W u₀) (u₁ : K₁ ⟶ I₁) (hu₁ : W u₁)
    (u₂ : K₂ ⟶ I₂) (hu₂ : W u₂)
    (v₀ : Γ.functor.obj I₀ ⟶ Φ'.functor.obj J₀) (hv₀ : W' v₀)
    (v₁ : Γ.functor.obj I₁ ⟶ Φ'.functor.obj J₁) (hv₁ : W' v₁)
    (v₂ : Γ.functor.obj I₂ ⟶ Φ'.functor.obj J₂) (hv₂ : W' v₂)
    (f : K₀ ⟶ K₁) (g : K₁ ⟶ K₂) :
    relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
        J₀ J₁ u₀ hu₀ u₁ hu₁ v₀ hv₀ v₁ hv₁ f ≫
      relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
        J₁ J₂ u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ g =
      relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
        J₀ J₂ u₀ hu₀ u₂ hu₂ v₀ hv₀ v₂ hv₂ (f ≫ g) := by
  ext
  · simpa only [Γ.functor.map_comp] using
      (totalRightDerivedResolutionTransport_comp Φ' S.X₁ L' h₁ J₀ J₁ J₂
        (Γ.functor.map u₀ ≫ v₀) (W'.comp_mem _ _ (Γ.map u₀ hu₀) hv₀)
        (Γ.functor.map u₁ ≫ v₁) (W'.comp_mem _ _ (Γ.map u₁ hu₁) hv₁)
        (Γ.functor.map u₂ ≫ v₂) (W'.comp_mem _ _ (Γ.map u₂ hu₂) hv₂)
        (Γ.functor.map f) (Γ.functor.map g))
  · simpa only [Γ.functor.map_comp] using
      (totalRightDerivedResolutionTransport_comp Φ' S.X₂ L' h₂ J₀ J₁ J₂
        (Γ.functor.map u₀ ≫ v₀) (W'.comp_mem _ _ (Γ.map u₀ hu₀) hv₀)
        (Γ.functor.map u₁ ≫ v₁) (W'.comp_mem _ _ (Γ.map u₁ hu₁) hv₁)
        (Γ.functor.map u₂ ≫ v₂) (W'.comp_mem _ _ (Γ.map u₂ hu₂) hv₂)
        (Γ.functor.map f) (Γ.functor.map g))
  · simpa only [Γ.functor.map_comp] using
      (totalRightDerivedResolutionTransport_comp Φ' S.X₃ L' h₃ J₀ J₁ J₂
        (Γ.functor.map u₀ ≫ v₀) (W'.comp_mem _ _ (Γ.map u₀ hu₀) hv₀)
        (Γ.functor.map u₁ ≫ v₁) (W'.comp_mem _ _ (Γ.map u₁ hu₁) hv₁)
        (Γ.functor.map u₂ ≫ v₂) (W'.comp_mem _ _ (Γ.map u₂ hu₂) hv₂)
        (Γ.functor.map f) (Γ.functor.map g))

/-- **The actual row-model characteristic uniquely determines the native row refinement.**
An original row map with the same composite against the earned target row-model
isomorphism is the native coefficient-row transport. This uses an actual original
model isomorphism, without a desired row-map equality or invertibility premise.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_unique
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v') (f : K ⟶ K')
    (a : S.map ((evaluation C' E').obj (Φ'.functor.obj J)) ⟶
      S.map ((evaluation C' E').obj (Φ'.functor.obj J')))
    (ha : a ≫ (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃
      J' u' hu' v' hv').hom =
      (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃ J u hu v hv).hom ≫
        rightDerivedCoefficientShortComplexMap L' W' S (B.map (L.map f))) :
    a = relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f := by
  apply (cancel_mono (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃
    J' u' hu' v' hv').hom).1
  exact ha.trans (relativeNativeCoefficientRowTransport_reader Γ L L' B ω S Φ' h₁ h₂ h₃
    J J' u hu u' hu' v hv v' hv' f).symm

/-- **Native row refinements retain only the literal localized source morphism.**
If $Lf=Lg$, the two native original coefficient-row maps agree by their actual
row-model characteristic. This does not identify the original cochain maps or
assume a selected lift in the source category.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_eq_of_localization_eq
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v')
    (f g : K ⟶ K') (hfg : L.map f = L.map g) :
    relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f =
      relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
        J J' u hu u' hu' v hv v' hv' g := by
  apply (cancel_mono (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃
    J' u' hu' v' hv').hom).1
  rw [relativeNativeCoefficientRowTransport_reader Γ L L' B ω S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f,
    relativeNativeCoefficientRowTransport_reader Γ L L' B ω S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' g, hfg]

/-- **A genuine source weak-map refinement gives an actual row isomorphism.**
If $f\in W$, its localized image is an isomorphism. The derived coefficient-row
functor maps that actual isomorphism to one, and the two earned original row-model
isomorphisms then prove that the native original row refinement is invertible.

Source: derived here. -/
theorem relativeNativeCoefficientRowTransport_isIso_of_weak
    {K K' I I' : C} (J J' : A')
    (u : K ⟶ I) (hu : W u) (u' : K' ⟶ I') (hu' : W u')
    (v : Γ.functor.obj I ⟶ Φ'.functor.obj J) (hv : W' v)
    (v' : Γ.functor.obj I' ⟶ Φ'.functor.obj J') (hv' : W' v')
    (f : K ⟶ K') (hf : W f) :
    IsIso (relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f) := by
  letI : IsIso (L.map f) := Localization.inverts L W f hf
  letI : IsIso (rightDerivedCoefficientShortComplexMap L' W' S (B.map (L.map f))) := by
    change IsIso ((rightDerivedCoefficientRowFunctor L' W' S).map (B.map (L.map f)))
    infer_instance
  have hi : IsIso (relativeNativeCoefficientRowTransport Γ L' S Φ' h₁ h₂ h₃
      J J' u hu u' hu' v hv v' hv' f ≫
      (relativeDerivedCoefficientRowModelIso Γ L L' B ω S Φ' h₁ h₂ h₃
        J' u' hu' v' hv').hom) := by
    rw [relativeNativeCoefficientRowTransport_reader]
    infer_instance
  exact (isIso_comp_right_iff _ _).1 hi

end CategoryTheory.Functor
