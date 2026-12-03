/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua
-/
module

public import Mathlib.Topology.Category.TopCat.EpiMono

/-!
# Subspace inclusions and maps in `TopCat`

For topological spaces in the given universe, subset inclusions and
restrictions of continuous maps define morphisms between the induced
subspaces. These restrictions preserve identities and composition, are
independent of the chosen subset-inclusion proof, and commute with the
inclusions into the ambient spaces.
-/

@[expose] public section

open CategoryTheory

namespace TopCat

universe w

section SubspaceGeneral

variable {X : TopCat.{w}} (S : Set X)

/-- For a topological space `X` and subset `S ⊆ X`, the inclusion of the
subspace `S` into `X` is a continuous morphism in `TopCat`. -/
noncomputable def subspaceIncl : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance : Mono (subspaceIncl S) := by
  rw [TopCat.mono_iff_injective]
  exact Subtype.val_injective

end SubspaceGeneral

section SubspaceInclOfSubset

variable {X : TopCat.{w}} {S T : Set X}

/-- For subsets `S ⊆ T` of a topological space `X`, inclusion defines a
continuous morphism between their induced subspaces. -/
noncomputable def subspaceInclOfSubset (h : S ⊆ T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom (ContinuousMap.inclusion h)

/-- For subsets `S ⊆ T ⊆ X`, the inclusion `S → T` followed by `T → X`
equals the direct subspace inclusion `S → X`. -/
@[reassoc]
lemma subspaceInclOfSubset_comp (h : S ⊆ T) :
    subspaceInclOfSubset (X := X) h ≫ subspaceIncl T = subspaceIncl S := by
  apply TopCat.hom_ext
  ext x
  rfl

end SubspaceInclOfSubset

section SubspaceMap

variable {X Y : TopCat.{w}} {S : Set X} {T : Set Y}

/-- For a continuous map `f : X → Y` between spaces in the same given
universe and subsets `S ⊆ X`, `T ⊆ Y` with `f(S) ⊆ T`, restricting `f`
gives a continuous morphism from the subspace `S` to the subspace `T`. -/
noncomputable def subspaceMap (f : X ⟶ Y) (h : Set.MapsTo f S T) :
    TopCat.of S ⟶ TopCat.of T :=
  TopCat.ofHom
    ⟨fun x => ⟨f x.1, h x.2⟩, by
      have hcont : Continuous (fun x : ↥S => f x.1) :=
        f.hom.continuous.comp continuous_subtype_val
      exact hcont.subtype_mk (fun x => h x.2)⟩

/-- The restricted subspace map is independent of the proof that it preserves the subsets. -/
theorem subspaceMap_proof_irrel (f : X ⟶ Y) (h₁ h₂ : Set.MapsTo f S T) :
    subspaceMap f h₁ = subspaceMap f h₂ := rfl

/-- For a subset `S` of a space `X` and any proof that the identity of
`X` maps `S` into itself, its restriction is the identity of the subspace `S`. -/
@[simp]
lemma subspaceMap_id (h : Set.MapsTo (𝟙 X) S S) :
    subspaceMap (𝟙 X) h = 𝟙 (TopCat.of S) := by
  apply TopCat.hom_ext
  ext x
  rfl

/-- Restricting the identity using its canonical subset-preservation proof gives the identity. -/
lemma subspaceMap_id_of (S : Set X) :
    subspaceMap (𝟙 X) (fun _ hx => hx : Set.MapsTo (𝟙 X) S S) = 𝟙 (TopCat.of S) :=
  subspaceMap_id _

/-- For continuous maps `f : X → Y`, `g : Y → Z` in the same universe and
subsets `S`, `T`, `U` with `f(S) ⊆ T`, `g(T) ⊆ U`, restricting `f ≫ g`
to `S → U` equals the composite of the restrictions `S → T → U`,
independently of the given proof for the composite. -/
private lemma subspaceMap_comp_proofs {Z : TopCat.{w}} {U : Set Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    {hf : Set.MapsTo f S T} {hg : Set.MapsTo g T U}
    {hfg : Set.MapsTo (f ≫ g) S U} :
    subspaceMap (f ≫ g) hfg = subspaceMap f hf ≫ subspaceMap g hg := by
  apply TopCat.hom_ext
  ext x
  rfl

/-- For continuous maps `f : X → Y`, `g : Y → Z` preserving the subsets
`S → T → U`, the restriction of `f ≫ g` using the composite subset proof
is the composite of the two restricted morphisms. -/
lemma subspaceMap_comp_of {Z : TopCat.{w}} {U : Set Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T U) :
    subspaceMap (f ≫ g) (fun _ hx => hg (hf hx)) =
      subspaceMap f hf ≫ subspaceMap g hg :=
  subspaceMap_comp_proofs

/-- Restrictions preserving `S → T → U` compose to the restriction of the composite. -/
@[simp]
lemma subspaceMap_comp {Z : TopCat.{w}} {U : Set Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T U) :
    subspaceMap f hf ≫ subspaceMap g hg =
      subspaceMap (f ≫ g) (fun _ hx => hg (hf hx)) :=
  (subspaceMap_comp_of f g hf hg).symm

/-- For a continuous map `f : X → Y` carrying `S ⊆ X` into `T ⊆ Y`,
restriction `S → T` followed by inclusion into `Y` equals inclusion of `S`
into `X` followed by `f`. -/
@[reassoc]
lemma subspaceMap_comp_subspaceIncl (f : X ⟶ Y) (h : Set.MapsTo f S T) :
    subspaceMap f h ≫ subspaceIncl T = subspaceIncl S ≫ f := by
  apply TopCat.hom_ext
  ext x
  rfl

end SubspaceMap

end TopCat

/-!
## Singular-homology interfaces

The singular-homology subspace and excision modules use these names in `AlgebraicTopology`.
Their maps are the canonical `TopCat` subspace maps above; the composition law keeps the
independent proof of preservation for the composite, and proof irrelevance identifies it with
the canonical composite proof.
-/

namespace AlgebraicTopology

universe w

/-- The canonical subspace inclusion used by singular homology. -/
noncomputable abbrev subspaceIncl {X : TopCat.{w}} (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.subspaceIncl S

/-- The canonical inclusion of nested subspaces used by singular homology. -/
noncomputable abbrev subspaceInclOfSubset {X : TopCat.{w}} {S T : Set X} (h : S ⊆ T) :
    TopCat.of S ⟶ TopCat.of T := TopCat.subspaceInclOfSubset h

/-- Nested subspace inclusions compose to the inclusion into the ambient space. -/
@[reassoc]
lemma subspaceInclOfSubset_comp {X : TopCat.{w}} {S T : Set X} (h : S ⊆ T) :
    subspaceInclOfSubset (X := X) h ≫ subspaceIncl T = subspaceIncl S :=
  TopCat.subspaceInclOfSubset_comp h

/-- The canonical restriction of a continuous map used by singular homology. -/
noncomputable abbrev subspaceMap {X Y : TopCat.{w}} {S : Set X} {T : Set Y}
    (f : X ⟶ Y) (h : Set.MapsTo f S T) : TopCat.of S ⟶ TopCat.of T :=
  TopCat.subspaceMap f h

/-- The restricted map is independent of its subset-preservation proof. -/
theorem subspaceMap_proof_irrel {X Y : TopCat.{w}} {S : Set X} {T : Set Y}
    (f : X ⟶ Y) (h₁ h₂ : Set.MapsTo f S T) : subspaceMap f h₁ = subspaceMap f h₂ :=
  TopCat.subspaceMap_proof_irrel f h₁ h₂

/-- Restricting the identity using any subset-preservation proof gives the identity. -/
@[simp]
lemma subspaceMap_id {X : TopCat.{w}} {S : Set X} (h : Set.MapsTo (𝟙 X) S S) :
    subspaceMap (𝟙 X) h = 𝟙 (TopCat.of S) := TopCat.subspaceMap_id h

/-- Restricting the identity using its canonical proof gives the identity. -/
lemma subspaceMap_id_of {X : TopCat.{w}} (S : Set X) :
    subspaceMap (𝟙 X) (fun _ hx => hx : Set.MapsTo (𝟙 X) S S) = 𝟙 (TopCat.of S) :=
  TopCat.subspaceMap_id_of S

/-- Composition of restricted maps is independent of the supplied composite proof.

The canonical `TopCat.subspaceMap_comp` supplies the opposite simplification direction. -/
lemma subspaceMap_comp {X Y Z : TopCat.{w}} {S : Set X} {T : Set Y} {U : Set Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} {hf : Set.MapsTo f S T} {hg : Set.MapsTo g T U}
    {hfg : Set.MapsTo (f ≫ g) S U} :
    subspaceMap (f ≫ g) hfg = subspaceMap f hf ≫ subspaceMap g hg :=
  (TopCat.subspaceMap_proof_irrel (f ≫ g) hfg (fun _ hx => hg (hf hx))).trans
    (TopCat.subspaceMap_comp_of f g hf hg)

/-- Restriction of a composite with the canonical preservation proof is the composite. -/
lemma subspaceMap_comp_of {X Y Z : TopCat.{w}} {S : Set X} {T : Set Y} {U : Set Z}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T U) :
    subspaceMap (f ≫ g) (fun _ hx => hg (hf hx)) = subspaceMap f hf ≫ subspaceMap g hg :=
  TopCat.subspaceMap_comp_of f g hf hg

/-- Restriction followed by subspace inclusion commutes with the ambient map. -/
@[reassoc]
lemma subspaceMap_comp_subspaceIncl {X Y : TopCat.{w}} {S : Set X} {T : Set Y}
    (f : X ⟶ Y) (h : Set.MapsTo f S T) :
    subspaceMap f h ≫ subspaceIncl T = subspaceIncl S ≫ f :=
  TopCat.subspaceMap_comp_subspaceIncl f h

end AlgebraicTopology
