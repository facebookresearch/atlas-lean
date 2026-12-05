/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Polydisc.Category
public import MathlibExt.CategoryTheory.Sites.RegularMapDescent

/-!
# Open-cover sites of regular polydisc bodies

For a chosen regularity theory, centered polydisc inclusions supply neighborhoods on which
regularity can be checked. Inclusions and their inverses on their open images are regular.
The resulting covers are jointly-surjective open embeddings with regular inverses. The objects
are reduced bodies only, not formal thickenings or Taylor-generated holomorphic maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set

namespace SyntheticDifferentialGeometry.Polydisc

universe u w

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- Locality and inverse regularity for a chosen polydisc map class `D`. `IsInverse hf` is a
predicate on the inverse, on its open range, of an open embedding `f`. Regularity after centered
inclusions around every point implies regularity; a selected inverse preserves regular maps
landing in its range; and centered inclusions and their inverses have the stated regularity. -/
class LocalMapClass (D : MapClass 𝕜) where
  /-- Predicate selecting regular inverses on the open range homeomorphism. -/
  IsInverse : {P Q : Polydisc 𝕜} → {f : P.toOpen → Q.toOpen} →
    Topology.IsOpenEmbedding f → Prop
  /-- Regularity after local centered parametrizations implies global regularity. -/
  local_mem : ∀ {P Q : Polydisc 𝕜} (f : P.toOpen → Q.toOpen),
    (∀ x, ∃ (c : P.Ambient) (r : ℝ) (hr : 0 < r)
      (hsub : (centered c r hr).carrier ⊆ P.carrier),
      x ∈ Set.range (centeredInclusionFun P c r hr hsub) ∧
        D.IsMap (f ∘ centeredInclusionFun P c r hr hsub)) → D.IsMap f
  /-- Inverses preserve regularity of maps landing in the embedding's image. -/
  inverse_comp_mem : ∀ {P Q R : Polydisc 𝕜} {f : P.toOpen → Q.toOpen}
    (hf : Topology.IsOpenEmbedding f) {g : R.toOpen → Q.toOpen},
    IsInverse hf → D.IsMap g → (hRange : ∀ x, g x ∈ Set.range f) →
      D.IsMap (fun x ↦ hf.toHomeomorph.symm ⟨g x, hRange x⟩)
  /-- Centered inclusions are regular whenever their positive-radius bodies are contained. -/
  inclusion_mem : ∀ (P : Polydisc 𝕜) (c : P.Ambient) (r : ℝ) (hr : 0 < r)
    (hsub : (centered c r hr).carrier ⊆ P.carrier),
    D.IsMap (centeredInclusionFun P c r hr hsub)
  /-- The inverse of each centered inclusion is regular on its open image. -/
  inclusion_inverse_mem : ∀ (P : Polydisc 𝕜) (c : P.Ambient) (r : ℝ) (hr : 0 < r)
    (hsub : (centered c r hr).carrier ⊆ P.carrier),
    IsInverse (centeredInclusionFun_isOpenEmbedding P c r hr hsub)

section Inclusions

variable {D : MapClass 𝕜} [LocalMapClass D]

/-- The regular centered-polydisc inclusion, leaving coordinates unchanged, for `r > 0`
and a specified containment in `P.carrier`. -/
def centeredInclusion (P : RegularPolydisc D) (c : P.Ambient) (r : ℝ) (hr : 0 < r)
    (hsub : (centered c r hr).carrier ⊆ P.carrier) :
    RegularPolydisc.ofPolydisc D (centered c r hr) ⟶ P :=
  homMk (centeredInclusionFun P c r hr hsub) (LocalMapClass.inclusion_mem P c r hr hsub)

end Inclusions

variable (D : MapClass 𝕜) [LocalMapClass D]

/-- The spatial presentation of `RegularPolydisc D`: regularity is `D.IsMap`, realization
retains the point function, distinguished embeddings have an inverse satisfying
`LocalMapClass.IsInverse`, and centered inclusions generate the neighborhood basis. -/
def localMapStructure : LocalMapStructure (toTopCat D) where
  IsRegular := D.IsMap
  map_regular f := isMap_hom f
  ofRegular f hf := homMk f hf
  map_ofRegular _ _ _ := rfl
  OpenEmbeddings := fun P Q f ↦ ∃ hf : Topology.IsOpenEmbedding f,
    LocalMapClass.IsInverse (D := D) (P := P) (Q := Q) hf
  open_embedding f h := by
    obtain ⟨hf, hinv⟩ := h
    exact {
      isOpenEmbedding := hf
      inverse_comp_regular := fun g hRange ↦
        LocalMapClass.inverse_comp_mem hf hinv (isMap_hom g) hRange }
  Basis := MorphismProperty.ofHoms (fun d :
    (Σ (P : RegularPolydisc D) (c : P.Ambient) (r : ℝ),
      {hr : 0 < r // (centered c r hr).carrier ⊆ P.carrier}) ↦
    centeredInclusion d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2)
  basis_open f hf := by
    obtain ⟨⟨P, c, r, hr, hsub⟩⟩ := hf
    exact ⟨centeredInclusionFun_isOpenEmbedding P c r hr hsub,
      LocalMapClass.inclusion_inverse_mem P c r hr hsub⟩
  basis_neighborhood P s hs x hx := by
    obtain ⟨r, hr, hsub, hx', hs'⟩ := exists_centeredInclusion_of_isOpen P hs hx
    exact ⟨RegularPolydisc.ofPolydisc D (centered x.1 r hr), centeredInclusion P x.1 r hr hsub,
      MorphismProperty.ofHoms.mk (⟨P, x.1, r, hr, hsub⟩ :
        Σ (Q : RegularPolydisc D) (c : Q.Ambient) (r : ℝ),
          {hr : 0 < r // (centered c r hr).carrier ⊆ Q.carrier}), hx', hs'⟩
  local_regular f hlocal := by
    apply LocalMapClass.local_mem
    intro x
    obtain ⟨U, k, ⟨⟨P, c, r, hr, hsub⟩⟩, hx, hreg⟩ := hlocal x
    exact ⟨c, r, hr, hsub, hx, hreg⟩

/-- The topology on `RegularPolydisc D` generated by jointly surjective families of open
embeddings whose inverses satisfy `LocalMapClass.IsInverse`. Base-change refinements consist of
regular open embeddings whose composites factor through a member; no pullbacks are assumed. -/
def bodyTopology : GrothendieckTopology (RegularPolydisc D) := (localMapStructure D).openTopology

instance : (bodyTopology D).Subcanonical :=
  inferInstanceAs (localMapStructure D).openTopology.Subcanonical

/-- Sheaves of types in universe `w` on the polydisc body site for the selected regularity `D`. -/
abbrev BodySheaf := Sheaf (bodyTopology D) (Type w)

end SyntheticDifferentialGeometry.Polydisc
