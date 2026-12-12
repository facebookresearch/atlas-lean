/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import MathlibExt.AlgebraicGeometry.SpecStalkLimit

/-!
# Isomorphisms of local rings spread out

* `AlgebraicGeometry.exists_mem_isOpenImmersion_of_isIso_stalkMap`: a morphism locally of finite
  presentation that induces an isomorphism of local rings at a point restricts to an open immersion
  on a neighbourhood of that point.

The inverse `Spec 𝒪_{Z,η} ⟶ Γ` of the local isomorphism is a morphism over `Z` from the limit
`Spec 𝒪_{Z,η} = lim W` of the affine open neighbourhoods `W` of `η = p ξ`
(`Scheme.isLimit_specStalkCone`), so it comes from a section `σ : W ⟶ Γ` of `p` over some `W`
(`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`). The two morphisms `σ ∘ p` and the
inclusion agree on `Spec 𝒪_{Γ,ξ}`, so they agree on some affine neighbourhood `W₁` of `ξ`
(`Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType`); then `p` maps `W₁` isomorphically onto
the open `σ⁻¹(W₁)` of `W`.

Reference: S. Lichtenstein, "Néron models", proof of Proposition 3.3.1, by Lemma 2.2.5 (EGA IV₃,
8.8.2, as cited there).
-/

@[expose] public section


open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- `Spec` of an isomorphism of local rings sends the closed point to the closed point.
private lemma specMap_inv_closedPoint {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (φ : R ⟶ S) [IsIso φ] :
    (inv (Spec.map φ)) (IsLocalRing.closedPoint R) = IsLocalRing.closedPoint S := by
  have : IsLocalHom φ.hom := isLocalHom_of_isIso φ
  have h (x : Spec R) : Spec.map φ (inv (Spec.map φ) x) = x := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  apply (Spec.map φ).homeomorph.injective
  change Spec.map φ _ = Spec.map φ _
  exact (h _).trans (IsLocalRing.comap_closedPoint φ.hom).symm

/-- **Isomorphisms of local rings spread out.** Let `p : Γ ⟶ Z` be a morphism of schemes locally of
finite presentation and `ξ` a point of `Γ` at which `p` induces an isomorphism of local rings
`𝒪_{Z, p ξ} ≅ 𝒪_{Γ, ξ}`. Then `p` restricts to an open immersion on an open neighbourhood `U` of
`ξ`: `U ⟶ Γ ⟶ Z` is an isomorphism onto an open subscheme of `Z`. -/
theorem exists_mem_isOpenImmersion_of_isIso_stalkMap {Γ Z : Scheme.{u}} (p : Γ ⟶ Z)
    [LocallyOfFinitePresentation p] (ξ : Γ) [IsIso (p.stalkMap ξ)] :
    ∃ U : Γ.Opens, ξ ∈ U ∧ IsOpenImmersion (U.ι ≫ p) := by
  set η := p ξ
  -- the inverse of the local isomorphism, as a morphism from `Spec 𝒪_{Z,η}` to `Γ` over `Z`
  let σ₀ : Spec (Z.presheaf.stalk η) ⟶ Γ := inv (Spec.map (p.stalkMap ξ)) ≫ Γ.fromSpecStalk ξ
  have hσ₀ : σ₀ ≫ p = Z.fromSpecStalk η := by
    simp only [σ₀, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      IsIso.inv_hom_id_assoc]
    rfl
  -- spread it out to a section `σ : W ⟶ Γ` of `p` over an affine neighbourhood `W` of `η`
  obtain ⟨hcZ⟩ := Scheme.isLimit_specStalkCone Z η
  have : ∀ {W W' : Scheme.AffineOpenNhds Z η} (f : W ⟶ W'),
      IsAffineHom ((Scheme.affineOpenNhdsDiagram Z η).map f) :=
    fun f => Scheme.isAffineHom_affineOpenNhdsDiagram_map Z η f
  have : ∀ W : Scheme.AffineOpenNhds Z η, CompactSpace ((Scheme.affineOpenNhdsDiagram Z η).obj W) :=
    fun W => by
      have : IsAffine (W.1 : Scheme) := W.2.1
      change CompactSpace (W.1 : Scheme)
      infer_instance
  have : ∀ W : Scheme.AffineOpenNhds Z η,
      QuasiSeparatedSpace ((Scheme.affineOpenNhdsDiagram Z η).obj W) :=
    fun W => by
      have : IsAffine (W.1 : Scheme) := W.2.1
      change QuasiSeparatedSpace (W.1 : Scheme)
      infer_instance
  let tZ : Scheme.affineOpenNhdsDiagram Z η ⟶ (Functor.const _).obj Z :=
    { app := fun W => W.1.ι
      naturality := fun W W' f => by
        change Z.homOfLE (leOfHom f) ≫ W'.1.ι = W.1.ι ≫ 𝟙 _
        rw [Scheme.homOfLE_ι, Category.comp_id] }
  obtain ⟨W, σ₁, hσ1, hσ2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (Scheme.affineOpenNhdsDiagram Z η) tZ p (Scheme.specStalkCone Z η) hcZ σ₀ (by
      ext W
      change W.1.fromSpecStalkOfMem η W.2.2 ≫ W.1.ι = σ₀ ≫ p
      rw [Scheme.Opens.fromSpecStalkOfMem_ι, hσ₀])
  let σ : (W.1 : Scheme) ⟶ Γ := σ₁
  have hσ1 : W.1.fromSpecStalkOfMem η W.2.2 ≫ σ = σ₀ := hσ1
  have hσ2 : σ ≫ p = W.1.ι := hσ2
  clear_value σ
  -- `σ` sends `η` to `ξ`
  have hσξ : σ ⟨η, W.2.2⟩ = ξ := by
    let c : Spec (Z.presheaf.stalk η) := IsLocalRing.closedPoint _
    have h1 : W.1.fromSpecStalkOfMem η W.2.2 c = ⟨η, W.2.2⟩ := by
      apply W.1.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact Scheme.fromSpecStalk_closedPoint
    rw [← h1, ← Scheme.Hom.comp_apply, hσ1]
    change Γ.fromSpecStalk ξ (inv (Spec.map (p.stalkMap ξ)) c) = ξ
    have h2 : inv (Spec.map (p.stalkMap ξ)) c = IsLocalRing.closedPoint (Γ.presheaf.stalk ξ) :=
      specMap_inv_closedPoint _
    rw [h2]
    exact Scheme.fromSpecStalk_closedPoint
  -- an affine neighbourhood `W₀` of `ξ` mapping into `W`
  have hξ : ξ ∈ p ⁻¹ᵁ W.1 := W.2.2
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hξV₀, hV₀W⟩ :=
    Γ.isBasis_affineOpens.exists_subset_of_mem_open hξ (p ⁻¹ᵁ W.1).isOpen
  let W₀ : Scheme.AffineOpenNhds Γ ξ := ⟨V₀, hV₀, hξV₀⟩
  let q₀ : (W₀.1 : Scheme) ⟶ W.1 := p.resLE W.1 W₀.1 hV₀W
  have hq₀ : q₀ ≫ W.1.ι = W₀.1.ι ≫ p := Scheme.Hom.resLE_comp_ι _ _
  -- `σ ∘ p` is the identity near `ξ`
  obtain ⟨hcΓ⟩ := Scheme.isLimit_specStalkCone Γ ξ
  have : ∀ {V V' : Scheme.AffineOpenNhds Γ ξ} (f : V ⟶ V'),
      IsAffineHom ((Scheme.affineOpenNhdsDiagram Γ ξ).map f) :=
    fun f => Scheme.isAffineHom_affineOpenNhdsDiagram_map Γ ξ f
  have : ∀ V : Scheme.AffineOpenNhds Γ ξ,
      CompactSpace ((Scheme.affineOpenNhdsDiagram Γ ξ).obj V) :=
    fun V => by
      have : IsAffine (V.1 : Scheme) := V.2.1
      change CompactSpace (V.1 : Scheme)
      infer_instance
  let tΓ : Scheme.affineOpenNhdsDiagram Γ ξ ⟶ (Functor.const _).obj Z :=
    { app := fun V => V.1.ι ≫ p
      naturality := fun V V' f => by
        change Γ.homOfLE (leOfHom f) ≫ V'.1.ι ≫ p = (V.1.ι ≫ p) ≫ 𝟙 _
        rw [Scheme.homOfLE_ι_assoc, Category.comp_id] }
  have hstalk : W₀.1.fromSpecStalkOfMem ξ W₀.2.2 ≫ q₀ =
      Spec.map (p.stalkMap ξ) ≫ W.1.fromSpecStalkOfMem η W.2.2 := by
    rw [← cancel_mono W.1.ι, Category.assoc, hq₀, Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  obtain ⟨W₁, f₁, hf₁⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (Scheme.affineOpenNhdsDiagram Γ ξ) tΓ p (Scheme.specStalkCone Γ ξ) hcΓ
    (i := W₀) W₀.1.ι (q₀ ≫ σ) rfl (by
      change W₀.1.ι ≫ p = (q₀ ≫ σ) ≫ p
      rw [Category.assoc, hσ2, hq₀]) (by
      change W₀.1.fromSpecStalkOfMem ξ W₀.2.2 ≫ W₀.1.ι =
        W₀.1.fromSpecStalkOfMem ξ W₀.2.2 ≫ q₀ ≫ σ
      rw [Scheme.Opens.fromSpecStalkOfMem_ι, ← Category.assoc, hstalk, Category.assoc, hσ1]
      simp only [σ₀, IsIso.hom_inv_id_assoc])
  change Γ.homOfLE (leOfHom f₁) ≫ W₀.1.ι = Γ.homOfLE (leOfHom f₁) ≫ q₀ ≫ σ at hf₁
  rw [Scheme.homOfLE_ι] at hf₁
  have hW₁W : W₁.1 ≤ p ⁻¹ᵁ W.1 := (show W₁.1 ≤ W₀.1 from leOfHom f₁).trans hV₀W
  let q₁ : (W₁.1 : Scheme) ⟶ W.1 := p.resLE W.1 W₁.1 hW₁W
  have hq₁ : q₁ ≫ W.1.ι = W₁.1.ι ≫ p := Scheme.Hom.resLE_comp_ι _ _
  have hq₁σ : q₁ ≫ σ = W₁.1.ι := by
    rw [hf₁, ← Category.assoc]
    congr 1
    rw [← cancel_mono W.1.ι, Category.assoc, hq₀, hq₁, Scheme.homOfLE_ι_assoc]
  -- `q₁` is an isomorphism onto the open `σ⁻¹(W₁)` of `W`
  let O : (W.1 : Scheme).Opens := σ ⁻¹ᵁ W₁.1
  have hO : Set.range q₁ ⊆ Set.range O.ι := by
    rw [O.range_ι]
    rintro _ ⟨a, rfl⟩
    change σ (q₁ a) ∈ W₁.1
    rw [← Scheme.Hom.comp_apply, hq₁σ]
    exact a.2
  let q' : (W₁.1 : Scheme) ⟶ O := IsOpenImmersion.lift O.ι q₁ hO
  have hq' : q' ≫ O.ι = q₁ := IsOpenImmersion.lift_fac _ _ _
  have hσO : Set.range (O.ι ≫ σ) ⊆ Set.range W₁.1.ι := by
    rw [W₁.1.range_ι]
    rintro _ ⟨o, rfl⟩
    exact (o.2 : σ o.1 ∈ W₁.1)
  let σ' : (O : Scheme) ⟶ W₁.1 := IsOpenImmersion.lift W₁.1.ι (O.ι ≫ σ) hσO
  have hσ' : σ' ≫ W₁.1.ι = O.ι ≫ σ := IsOpenImmersion.lift_fac _ _ _
  have : IsIso q' := ⟨σ', by
      rw [← cancel_mono W₁.1.ι, Category.assoc, hσ', ← Category.assoc, hq', hq₁σ,
        Category.id_comp], by
      rw [← cancel_mono O.ι, ← cancel_mono W.1.ι]
      simp only [Category.assoc, Category.id_comp]
      rw [reassoc_of% hq', hq₁, ← Category.assoc, hσ', Category.assoc, hσ2]⟩
  refine ⟨W₁.1, W₁.2.2, ?_⟩
  rw [← hq₁, ← hq']
  infer_instance

end AlgebraicGeometry
