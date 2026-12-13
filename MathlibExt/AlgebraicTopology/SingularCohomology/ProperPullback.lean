/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.Relative
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import MathlibExt.Topology.Category.TopCat.Subspace

/-! # Proper pullback on compactly supported singular cohomology -/

public noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite Set TopologicalSpace
namespace AlgebraicTopology.CompactPullback
universe u
variable {X Y Z : TopCat.{u}} (G : AddCommGrpCat.{u}) (n : ℕ)

/- A support in the source may be larger than the inverse image of the target support. -/
@[expose] def pairMap (f : X ⟶ Y) (K : Compacts Y) (L : Compacts X)
    (h : f ⁻¹' (K : Set Y) ⊆ L) :
    TopPair.ofSubset (X := X) (L : Set X)ᶜ ⟶ TopPair.ofSubset (X := Y) (K : Set Y)ᶜ :=
  TopPair.ofHom f (TopCat.subspaceMap f (fun _ hx hy => hx (h hy))) rfl

/-- **Pullback at one compact support.**
Let $f:X\to Y$ be continuous, let $K\subseteq Y$ be compact, and let a compact $L\subseteq X$
contain $f^{-1}K$. Pullback on pairs gives a map from $H^n(Y,Y\setminus K;G)$ to
$H^n(X,X\setminus L;G)$. The preimage $f^{-1}K$ need not be compact: even then, the map of
pairs gives a pullback at $L$, with no stage indexed by $f^{-1}K$.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 244–245, and §3.H, p. 334. The single-bound statement is
derived directly from the map of pairs. When $f^{-1}K$ is compact, enlarging it to $L$ is a
transition in the compact-subset direct system. -/
@[expose] def pullAt (f : X ⟶ Y) (K : Compacts Y) (L : Compacts X) (h : f ⁻¹' (K : Set Y) ⊆ L) :=
  (relativeSingularCohomologyFunctor G n).map (pairMap f K L h).op

lemma pullAt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (K : Compacts Z) (L : Compacts Y) (M : Compacts X)
    (h : g ⁻¹' (K : Set Z) ⊆ L) (k : f ⁻¹' (L : Set Y) ⊆ M) :
    pullAt G n g K L h ≫ pullAt G n f L M k =
      pullAt G n (f ≫ g) K M (fun _ e => k (h e)) := by
  unfold pullAt; rw [← Functor.map_comp]; rfl

/- The diagram uses the actual relative singular cohomology arrows when a support grows. -/
@[expose] def stages (X : TopCat.{u}) : Compacts X ⥤ AddCommGrpCat.{u} where
  obj K := (relativeSingularCohomologyFunctor G n).obj (op (TopPair.ofSubset (X := X) (K : Set X)ᶜ))
  map {K L} h := pullAt G n (𝟙 X) K L (leOfHom h)
  map_id _ := (relativeSingularCohomologyFunctor G n).map_id _
  map_comp h k := (pullAt_comp G n (𝟙 X) (𝟙 X) _ _ _ (leOfHom h) (leOfHom k)).symm

/- Compact inverse image in Hatcher's compact-preimage sense; no separation assumption. -/
@[expose] def inverseImage (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y))) :
    Compacts Y →o Compacts X where
  toFun K := ⟨f ⁻¹' (K : Set Y), hf K⟩
  monotone' _ _ h := preimage_mono h

private def leg (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y)))
    (K : Compacts Y) : (stages G n Y).obj K ⟶ colimit (stages G n X) :=
  pullAt G n f K (inverseImage f hf K) Subset.rfl ≫ colimit.ι (stages G n X) (inverseImage f hf K)

private def cocone (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y))) :
    Cocone (stages G n Y) where
  pt := colimit (stages G n X)
  ι := { app := leg G n f hf
         naturality := fun K L h => by
           dsimp only [Functor.const_obj_map, Category.comp_id]
           let a := inverseImage f hf
           let k : a K ⟶ a L := homOfLE (a.monotone (leOfHom h))
           change pullAt G n (𝟙 Y) K L _ ≫ pullAt G n f L (a L) _ ≫ colimit.ι (stages G n X) (a L) =
             pullAt G n f K (a K) _ ≫ colimit.ι (stages G n X) (a K)
           rw [← colimit.w (stages G n X) k, ← Category.assoc, pullAt_comp]
           change _ = pullAt G n f K (a K) _ ≫ pullAt G n (𝟙 X) (a K) (a L) _ ≫ _
           rw [← Category.assoc, pullAt_comp]; rfl }

/-- **Proper maps pull compactly supported singular cohomology back.**
If $f:X\to Y$ is continuous and inverse images of compact sets are compact, then for any
abelian group $G$ it induces $f^*:H_c^n(Y;G)\to H_c^n(X;G)$. Here compactly supported
cohomology is the direct limit of $H^n(Y,Y\setminus K;G)$ over compact $K$. A class at
$K$ pulls back at $f^{-1}K$ by the map of pairs; enlarging that support gives the same
limit class. Identities act as identities and composition reverses the order of pullback.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, pp. 244–245, and §3.H, pp. 334–335. -/
def pullback (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y))) :
    colimit (stages G n Y) ⟶ colimit (stages G n X) := colimit.desc _ (cocone G n f hf)

@[reassoc] lemma fromStage (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y)))
    (K : Compacts Y) : colimit.ι (stages G n Y) K ≫ pullback G n f hf =
      pullAt G n f K (inverseImage f hf K) Subset.rfl ≫ colimit.ι (stages G n X) _ :=
  colimit.ι_desc (cocone G n f hf) K

lemma fromStage_bound (f : X ⟶ Y) (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y)))
    (K : Compacts Y) (L : Compacts X) (h : f ⁻¹' (K : Set Y) ⊆ L) :
    colimit.ι (stages G n Y) K ≫ pullback G n f hf =
      pullAt G n f K L h ≫ colimit.ι (stages G n X) L := by
  let A := inverseImage f hf K
  let k : A ⟶ L := homOfLE h
  rw [fromStage, ← colimit.w (stages G n X) k]
  change pullAt G n f K A _ ≫ pullAt G n (𝟙 X) A L _ ≫ _ = _
  rw [← Category.assoc, pullAt_comp]; rfl

@[simp] lemma pullback_id (X : TopCat.{u}) :
    pullback G n (𝟙 X) (fun K => K.isCompact) = 𝟙 _ := by
  apply colimit.hom_ext; intro K; rw [fromStage, Category.comp_id]
  exact colimit.w (stages G n X) (𝟙 K)

lemma pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ K : Compacts Y, IsCompact (f ⁻¹' (K : Set Y)))
    (hg : ∀ K : Compacts Z, IsCompact (g ⁻¹' (K : Set Z))) :
    pullback G n (f ≫ g) (fun K => hf (inverseImage g hg K)) =
      pullback G n g hg ≫ pullback G n f hf := by
  apply colimit.hom_ext; intro K
  rw [fromStage, fromStage_assoc, fromStage, ← Category.assoc, pullAt_comp]; rfl

end AlgebraicTopology.CompactPullback
