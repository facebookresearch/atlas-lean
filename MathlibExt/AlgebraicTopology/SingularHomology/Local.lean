/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision

/-!
# Local singular homology and open embeddings

The map of punctured pairs induced by an open embedding factors as a homeomorphism onto its
image followed by the excision map for that image and the complement of the marked point.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, proof of
  Theorem 2.26 and the following discussion of local homology, p. 126.
  Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Set Topology

universe u

namespace AlgebraicTopology

/-- **Local singular homology at a point.** For a topological space $X$, a point $x\in X$,
an abelian group $G$, and a nonnegative integer $n$, the degree-$n$ local homology group
at $x$ with coefficients in $G$ is $H_n(X,X\setminus\{x\};G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, following Theorem 2.26, for integer coefficients. -/
noncomputable abbrev localSingularHomology (G : AddCommGrpCat.{u}) (n : ℕ)
    (X : TopCat.{u}) (x : X) : AddCommGrpCat.{u} :=
  (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset ({x}ᶜ : Set X))

/-- **Map of punctured pairs.** A continuous $f:X\to Y$ that sends every point other than $x$
to a point other than $f(x)$ gives a map $(X,X\setminus\{x\})\to(Y,Y\setminus\{f(x)\})$
by restriction on the complements.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 118 (maps of pairs) and p. 126 (local homology). -/
noncomputable def puncturedPairMap {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X)
    (h : ∀ z, z ≠ x → f z ≠ f x) :
    TopPair.ofSubset ({x}ᶜ : Set X) ⟶ TopPair.ofSubset ({f x}ᶜ : Set Y) :=
  TopPair.ofHom f (TopCat.subspaceMap f (show MapsTo f {x}ᶜ {f x}ᶜ from h)) (by ext; rfl)

/-- **Open embeddings induce local homology isomorphisms at closed points.** Let $f:X\to Y$
be an open embedding and suppose that $\{f(x)\}$ is closed in $Y$. For any abelian group $G$
and $n\ge 0$, the map from $H_n(X,X\setminus\{x\};G)$ to $H_n(Y,Y\setminus\{f(x)\};G)$
induced by $f$ is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, after Theorem 2.26, for integral local homology under open
neighborhood inclusions and homeomorphisms in spaces with closed points. The result for open
embeddings with arbitrary abelian coefficients and only the marked target point closed is
proved here. -/
theorem isIso_localSingularHomologyMap_of_isOpenEmbedding (G : AddCommGrpCat.{u}) (n : ℕ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsOpenEmbedding f) (x : X)
    (hclosed : IsClosed ({f x} : Set Y)) :
    IsIso ((relativeSingularHomologyFunctor _ G n).map
      (puncturedPairMap f x fun _ => hf.injective.ne)) := by
  let U : Set Y := range f
  let A : Set Y := {f x}ᶜ
  have hpre : ({x}ᶜ : Set X) = f ⁻¹' (A ∩ U) := by
    ext z
    change z ≠ x ↔ f z ≠ f x ∧ f z ∈ range f
    simp [hf.injective.eq_iff]
  let e := (Homeomorph.setCongr hpre).trans
    (hf.isEmbedding.homeomorphOfSubsetRange (inter_subset_right (s := A) (t := U)))
  let c : TopPair.ofSubset ({x}ᶜ : Set X) ≅ excisionSourcePair Y A U :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo e)
      (TopCat.isoOfHomeo hf.isEmbedding.toHomeomorph) (by ext; rfl)
  have hc : (univ : Set Y) ⊆ interior A ∪ interior U := by
    rw [hclosed.isOpen_compl.interior_eq, hf.isOpen_range.interior_eq]
    intro y _
    by_cases h : y = f x
    · exact Or.inr (h ▸ mem_range_self x)
    · exact Or.inl h
  have he : IsIso ((relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom Y A U)) :=
    isIso_excisionHomologyMap Y A U G hc n
  have heq : puncturedPairMap f x (fun _ => hf.injective.ne) =
      c.hom ≫ excisionTopPairHom Y A U := by ext <;> rfl
  rw [heq]
  erw [(relativeSingularHomologyFunctor AddCommGrpCat.{u} G n).map_comp]
  exact (((relativeSingularHomologyFunctor _ G n).mapIso c) ≪≫
    asIso ((relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom Y A U))).isIso_hom

/-- **Homeomorphic open neighborhoods have isomorphic local homology.** Let $U\subseteq X$
and $V\subseteq Y$ be open, $x\in U$, and $e:U\to V$ a homeomorphism. If $x$ and $e(x)$
are closed points of their ambient spaces, then for all $n\ge 0$ and abelian groups $G$,
$H_n(X,X\setminus\{x\};G)\cong H_n(Y,Y\setminus\{e(x)\};G)$. The comparison restricts to
$U$, transports along $e$, and includes $V$ in $Y$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, after Theorem 2.26, for integral local homology under
homeomorphisms and restriction to open neighborhoods in spaces with closed points. The comparison
with arbitrary abelian coefficients and only the two marked points closed is derived here. -/
noncomputable def localSingularHomologyNeighborhoodIso (G : AddCommGrpCat.{u}) (n : ℕ)
    {X Y : TopCat.{u}} {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (x : U) (hx : IsClosed ({(x : X)} : Set X))
    (hy : IsClosed ({(e x : Y)} : Set Y)) :
    localSingularHomology G n X x ≅ localSingularHomology G n Y (e x) := by
  let F : TopPair.{u} ⥤ AddCommGrpCat.{u} := relativeSingularHomologyFunctor _ G n
  let i := TopCat.subspaceIncl U
  let f : TopCat.of U ⟶ Y := (TopCat.isoOfHomeo e).hom ≫ TopCat.subspaceIncl V
  have hi : IsOpenEmbedding i := hU.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let a := F.map (puncturedPairMap i x fun _ => hi.injective.ne)
  let b := F.map (puncturedPairMap f x fun _ => hf.injective.ne)
  have : IsIso a := isIso_localSingularHomologyMap_of_isOpenEmbedding G n i hi x hx
  have : IsIso b := isIso_localSingularHomologyMap_of_isOpenEmbedding G n f hf x hy
  let e₁ := asIso a
  let e₂ := asIso b
  exact e₁.symm ≪≫ e₂

end AlgebraicTopology
