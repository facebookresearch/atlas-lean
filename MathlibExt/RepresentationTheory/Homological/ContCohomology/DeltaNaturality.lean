/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-!
# Naturality of the connecting map of continuous cohomology

The connecting map `ContinuousCohomology.δ` of a short complex `0 → X₁ → X₂ → X₃ → 0` of
topological representations satisfying `TopRep.ContShortExact` is natural. For a morphism `F` of
such short complexes over the same locally compact group, `F.τ₁` and `F.τ₃` induce maps commuting
with the connecting maps (`ContinuousCohomology.δ_naturality`). More generally, for a continuous
homomorphism `φ : H →ₜ* G` of locally compact groups and maps `res φ Xᵢ ⟶ X'ᵢ` compatible with
the two short complexes, the induced maps `Hⁿ(G, Xᵢ) → Hⁿ(H, X'ᵢ)` commute with the connecting
maps (`ContinuousCohomology.δ_naturality_res`). Restriction along `φ` preserves
`TopRep.ContShortExact`, so, when the absolute Galois groups involved are locally compact, the
connecting map sends the Tate–Shafarevich group of `X₃` into that of `X₁`
(`ContinuousCohomology.δ_mem_tateShafarevich`).

Both naturality statements come from `HomologicalComplex.HomologySequence.δ_naturality` for the
induced morphism of short exact sequences of forgotten cochain complexes.
-/

@[expose] public section

universe u v

open CategoryTheory TopRep

namespace ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

-- Naturality of `toModuleCatHomologyIso` along a continuous homomorphism.
private lemma toModuleCatHomologyIso_hom_naturality_res {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) (n : ℕ) :
    (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ f n) ≫ (toModuleCatHomologyIso Y n).hom =
      (toModuleCatHomologyIso X n).hom ≫ HomologicalComplex.homologyMap
        (((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map
          (cochainsMap φ f)) n :=
  ShortComplex.mapHomologyIso_inv_naturality _ _

-- Naturality of `toModuleCatHomologyIso` along a continuous homomorphism, inverse form.
private lemma toModuleCatHomologyIso_inv_naturality_res {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map
          (cochainsMap φ f)) n ≫ (toModuleCatHomologyIso Y n).inv =
      (toModuleCatHomologyIso X n).inv ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsMap φ f))
    (forget₂ (TopModuleCat k) (ModuleCat k))

-- Composing with a cochain map along the identity on the target side.
private lemma cochainsMap_comp_id (φ : H →ₜ* G) {X : TopRep k G} {Y Z : TopRep k H}
    (σ : res φ X ⟶ Y) (b : Y ⟶ Z) :
    cochainsMap φ σ ≫ cochainsMap (.id H) b = cochainsMap φ (σ ≫ b) :=
  (cochainsMap_comp φ (.id H) σ b).symm

-- Composing with a cochain map along the identity on the source side.
private lemma id_comp_cochainsMap (φ : H →ₜ* G) {X Y : TopRep k G} {Z : TopRep k H}
    (a : X ⟶ Y) (σ : res φ Y ⟶ Z) :
    cochainsMap (.id G) a ≫ cochainsMap φ σ =
      cochainsMap φ ((resFunctor (φ : H →* G)).map a ≫ σ) :=
  (cochainsMap_comp (.id G) φ a σ).symm

section

variable [LocallyCompactSpace G] [LocallyCompactSpace H] (φ : H →ₜ* G)
  {S : ShortComplex (TopRep k G)} {S' : ShortComplex (TopRep k H)}
  (hS : ContShortExact S) (hS' : ContShortExact S')
  (τ₁ : res φ S.X₁ ⟶ S'.X₁) (τ₂ : res φ S.X₂ ⟶ S'.X₂) (τ₃ : res φ S.X₃ ⟶ S'.X₃)

-- The cochain-level form of `δ_naturality_res`.
private lemma cochains_δ_naturality_res
    (comm₁₂ : τ₁ ≫ S'.f = (resFunctor (φ : H →* G)).map S.f ≫ τ₂)
    (comm₂₃ : τ₂ ≫ S'.g = (resFunctor (φ : H →* G)).map S.g ≫ τ₃) (i j : ℕ) (hij : i + 1 = j) :
    (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij ≫
      HomologicalComplex.homologyMap
        (((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map
          (cochainsMap φ τ₁)) j =
    HomologicalComplex.homologyMap
        (((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map
          (cochainsMap φ τ₃)) i ≫
      (map_cochainsModuleCatFunctor_shortExact hS').δ i j hij := by
  let Fm := (forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)
  refine HomologicalComplex.HomologySequence.δ_naturality (c := ComplexShape.up ℕ)
    (ShortComplex.homMk (S₁ := S.map (cochainsModuleCatFunctor k G))
      (S₂ := S'.map (cochainsModuleCatFunctor k H)) _ (Fm.map (cochainsMap φ τ₂)) _ ?_ ?_)
    _ _ i j hij
  · exact (Fm.map_comp _ _).symm.trans ((congrArg Fm.map ((cochainsMap_comp_id φ τ₁ S'.f).trans
      ((congrArg (cochainsMap φ) comm₁₂).trans (id_comp_cochainsMap φ S.f τ₂).symm))).trans
        (Fm.map_comp _ _))
  · exact (Fm.map_comp _ _).symm.trans ((congrArg Fm.map ((cochainsMap_comp_id φ τ₂ S'.g).trans
      ((congrArg (cochainsMap φ) comm₂₃).trans (id_comp_cochainsMap φ S.g τ₃).symm))).trans
        (Fm.map_comp _ _))

-- Naturality of `δ` along a continuous homomorphism `φ : H →ₜ* G` of locally compact groups. The
-- morphism of short complexes is given by its three components `res φ Xᵢ ⟶ X'ᵢ` and its two
-- commutation squares.
theorem δ_naturality_res
    (comm₁₂ : τ₁ ≫ S'.f = (resFunctor (φ : H →* G)).map S.f ≫ τ₂)
    (comm₂₃ : τ₂ ≫ S'.g = (resFunctor (φ : H →* G)).map S.g ≫ τ₃) (i j : ℕ) (hij : i + 1 = j) :
    δ hS i j hij ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ τ₁ j) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map φ τ₃ i) ≫ δ hS' i j hij := by
  let Fm := (forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex (ComplexShape.up ℕ)
  have h := cochains_δ_naturality_res φ hS hS' τ₁ τ₂ τ₃ comm₁₂ comm₂₃ i j hij
  let F := forget₂ (TopModuleCat k) (ModuleCat k)
  let D₁ := (map_cochainsModuleCatFunctor_shortExact hS).δ i j hij
  let D₂ := (map_cochainsModuleCatFunctor_shortExact hS').δ i j hij
  calc δ hS i j hij ≫ F.map (map φ τ₁ j)
      = (toModuleCatHomologyIso S.X₃ i).hom ≫ D₁ ≫ (toModuleCatHomologyIso S.X₁ j).inv ≫
          F.map (map φ τ₁ j) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = (toModuleCatHomologyIso S.X₃ i).hom ≫ D₁ ≫
          HomologicalComplex.homologyMap (Fm.map (cochainsMap φ τ₁)) j ≫
            (toModuleCatHomologyIso S'.X₁ j).inv :=
        congrArg (fun t ↦ (toModuleCatHomologyIso S.X₃ i).hom ≫ D₁ ≫ t)
          (toModuleCatHomologyIso_inv_naturality_res φ τ₁ j).symm
    _ = (toModuleCatHomologyIso S.X₃ i).hom ≫
          HomologicalComplex.homologyMap (Fm.map (cochainsMap φ τ₃)) i ≫ D₂ ≫
            (toModuleCatHomologyIso S'.X₁ j).inv :=
        congrArg ((toModuleCatHomologyIso S.X₃ i).hom ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (toModuleCatHomologyIso S'.X₁ j).inv) h).trans (Category.assoc _ _ _)))
    _ = F.map (map φ τ₃ i) ≫ δ hS' i j hij :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ D₂ ≫ (toModuleCatHomologyIso S'.X₁ j).inv)
            (toModuleCatHomologyIso_hom_naturality_res φ τ₃ i).symm).trans (Category.assoc _ _ _))

end

/-- Let `S₁` and `S₂` be short complexes `0 → X₁ → X₂ → X₃ → 0` of topological representations of
a locally compact group `G`, both satisfying `TopRep.ContShortExact`, and let `F : S₁ ⟶ S₂` be a
morphism of short complexes. Then for `j = i + 1`, as maps `Hⁱ(G, S₁.X₃) → Hʲ(G, S₂.X₁)` of the
underlying `k`-modules, the map induced by `F.τ₁` after the connecting map of `S₁` equals the
connecting map of `S₂` after the map induced by `F.τ₃`. -/
theorem δ_naturality [LocallyCompactSpace G] {S₁ S₂ : ShortComplex (TopRep k G)}
    (h₁ : ContShortExact S₁) (h₂ : ContShortExact S₂) (F : S₁ ⟶ S₂) (i j : ℕ)
    (hij : i + 1 = j) :
    δ h₁ i j hij ≫ (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₁ j) =
      (forget₂ (TopModuleCat k) (ModuleCat k)).map (map (.id G) F.τ₃ i) ≫ δ h₂ i j hij :=
  δ_naturality_res (.id G) h₁ h₂ F.τ₁ F.τ₂ F.τ₃ F.comm₁₂ F.comm₂₃ i j hij

-- A short complex over `G`, restricted along `φ : H →* G`.
private abbrev resShortComplex (φ : H →* G) (S : ShortComplex (TopRep k G)) :
    ShortComplex (TopRep k H) :=
  ShortComplex.mk ((resFunctor φ).map S.f) ((resFunctor φ).map S.g)
    (TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x ↦
      congr($(S.zero).hom x))))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
-- Restriction along a continuous homomorphism preserves `TopRep.ContShortExact`.
private lemma contShortExact_resShortComplex (φ : H →ₜ* G) {S : ShortComplex (TopRep k G)}
    (hS : ContShortExact S) : ContShortExact (resShortComplex (φ : H →* G) S) where
  isEmbedding_f := hS.isEmbedding_f
  exact := hS.exact
  exists_section := hS.exists_section
  continuous_smul := hS.continuous_smul.comp ((map_continuous φ).prodMap continuous_id)

-- When the absolute Galois groups of `K` and of every `f w` are locally compact, the connecting
-- map sends the Tate–Shafarevich group of `X₃` into that of `X₁`.
theorem δ_mem_tateShafarevich {K : Type v} {V : Type*} [Field K] (f : V → Type v)
    [∀ w, Field (f w)] [∀ w, Algebra K (f w)] [LocallyCompactSpace (Field.absoluteGaloisGroup K)]
    [∀ w, LocallyCompactSpace (Field.absoluteGaloisGroup (f w))]
    {S : ShortComplex (TopRep ℤ (Field.absoluteGaloisGroup K))} (hS : ContShortExact S)
    (i j : ℕ) (hij : i + 1 = j) {x : continuousCohomology i S.X₃}
    (hx : x ∈ tateShafarevich f S.X₃ i) :
    (δ hS i j hij).hom x ∈ tateShafarevich f S.X₁ j := by
  rw [mem_tateShafarevich] at hx ⊢
  intro w
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (f w))
  have h := δ_naturality_res φ hS (contShortExact_resShortComplex φ hS) (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) i j hij
  have e := congr($(h).hom x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  exact e.trans ((congrArg _ (hx w)).trans (map_zero _))

end ContinuousCohomology
