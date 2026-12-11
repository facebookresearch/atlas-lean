/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import MathlibExt.AlgebraicTopology.SingularHomology.Subspace.Basic
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology

/-!
# Finite-support coordinates for maps on relative singular chains

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 111, 115 and 118, §2.2, pp. 153–154, and §3.A, p. 261.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

namespace AlgebraicTopology.RelativeSimplexCoordinates

universe u

variable {X Y : TopCat.{u}} (A : Set X) (G : AddCommGrpCat.{u}) (n : ℕ)

abbrev Outside := {σ : (TopCat.toSSet.obj X) _⦋n⦌ // ¬ Set.range (X.toSSetObjEquiv _ σ) ⊆ A}

private abbrev seq := (singularPairShortComplexFunctor AddCommGrpCat.{u} G).obj (TopPair.ofSubset A)

private abbrev row := (seq A G).map (eval _ _ n)

private abbrev exactRow := (singularPairShortComplex_shortExact AddCommGrpCat.{u} G
  (TopPair.ofSubset A)).map_of_exact (eval _ _ n)

private abbrev leg (σ : (TopCat.toSSet.obj X) _⦋n⦌) : G ⟶ (seq A G).X₃.X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ ≫ (seq A G).g.f n

private def term (σ : (TopCat.toSSet.obj X) _⦋n⦌) : G ⟶ AddCommGrpCat.of (Outside A n →₀ G) := by
  classical
  exact if h : Set.range (X.toSSetObjEquiv _ σ) ⊆ A then 0 else
    AddCommGrpCat.ofHom (Finsupp.singleAddHom ⟨σ, h⟩)

private def project : (seq A G).X₂.X n ⟶ AddCommGrpCat.of (Outside A n →₀ G) :=
  Sigma.desc (term A G n)

private lemma project_ι (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ project A G n = term A G n σ :=
  Sigma.ι_comp_desc _ _

private lemma kills : (row A G n).f ≫ project A G n = 0 := by
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of A)) (R := G)
  intro τ
  let j := TopCat.toSSet.map (subspaceIncl A)
  erw [SSet.ι_chainComplexMap_f_assoc _ _ j G τ, project_ι, comp_zero]
  apply dite_eq_left
  rintro _ ⟨z, rfl⟩
  exact ((TopCat.of A).toSSetObjEquiv _ τ z).property

private def toCoordinates : (seq A G).X₃.X n ⟶ AddCommGrpCat.of (Outside A n →₀ G) := by
  have := (exactRow A G n).epi_g
  exact (exactRow A G n).exact.desc (project A G n) (kills A G n)

private lemma leg_toCoordinates (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    leg A G n σ ≫ toCoordinates A G n = term A G n σ := by
  have := (exactRow A G n).epi_g
  change (_ ≫ (row A G n).g) ≫ (exactRow A G n).exact.desc _ _ = _
  erw [Category.assoc, ShortComplex.Exact.g_desc]
  exact project_ι A G n σ

private def expand : AddCommGrpCat.of (Outside A n →₀ G) ⟶ (seq A G).X₃.X n :=
  AddCommGrpCat.ofHom (Finsupp.liftAddHom fun σ : Outside A n => (leg A G n σ.val).hom)

private lemma expand_single (σ : Outside A n) (g : G) :
    expand A G n (Finsupp.single σ g) = leg A G n σ.val g := by
  change (Finsupp.liftAddHom (fun τ : Outside A n => (leg A G n τ.val).hom))
    (Finsupp.single σ g) = _
  simp

private lemma term_expand (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    term A G n σ ≫ expand A G n = leg A G n σ := by
  classical
  by_cases h : Set.range (X.toSSetObjEquiv _ σ) ⊆ A
  · rw [term, dite_eq_left h, zero_comp]
    change σ ∈ (subordinateSet A).obj _ at h
    rw [← range_subspaceIncl_eq_subordinateSet A] at h
    obtain ⟨τ, rfl⟩ := h
    let j := TopCat.toSSet.map (subspaceIncl A)
    change 0 = (TopCat.toSSet.obj X).ιChainComplex (j.app _ τ) ≫ (row A G n).g
    erw [← SSet.ι_chainComplexMap_f_assoc _ _ j G τ]
    change 0 = _ ≫ (row A G n).f ≫ (row A G n).g
    erw [(row A G n).zero, comp_zero]
  · rw [term, dite_eq_right h]
    exact ConcreteCategory.ext_apply (expand_single A G n ⟨σ, h⟩)

/-- **Relative chains as finite sums of singular simplices not contained in the subspace.**
For a space $X$, a subspace $A$, an abelian group $G$, and $n\geq 0$, the relative singular
chain group $C_n(X,A;G)$ is isomorphic to the group of finitely supported $G$-valued functions
on the singular $n$-simplices of $X$ whose images are not contained in $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.A, p. 261. -/
def coordinates : ((relativeSingularChainFunctor _ G).obj (TopPair.ofSubset A)).X n ≅
    AddCommGrpCat.of (Outside A n →₀ G) where
  hom := toCoordinates A G n
  inv := expand A G n
  hom_inv_id := by
    have := (exactRow A G n).epi_g
    apply (cancel_epi (row A G n).g).mp
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X) (R := G)
    intro σ
    change _ ≫ (row A G n).g ≫ toCoordinates A G n ≫ expand A G n = _
    erw [← Category.assoc ((TopCat.toSSet.obj X).ιChainComplex σ), ← Category.assoc]
    change (leg A G n σ ≫ toCoordinates A G n) ≫ expand A G n = _
    erw [leg_toCoordinates, term_expand, Category.comp_id]
    rfl
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro σ g
    change toCoordinates A G n (expand A G n (Finsupp.single σ g)) = Finsupp.single σ g
    rw [expand_single]
    have h := ConcreteCategory.congr_hom (leg_toCoordinates A G n σ.val) g
    rw [term, dite_eq_right σ.property] at h
    exact h

lemma coordinates_inv_single (σ : Outside A n) (g : G) :
    (coordinates A G n).inv (Finsupp.single σ g) =
      (relativeSingularChainQuotient _ G (TopPair.ofSubset A)).f n
        ((TopCat.toSSet.obj X).ιChainComplex (R := G) σ.val g) := expand_single A G n σ g

variable (B : Set Y)

/-- **Pushforward of relative simplex coefficients.**
For subspaces $A\subseteq X$ and $B\subseteq Y$, let $f:X\to Y$ be continuous.
On finite sums indexed by singular $n$-simplices outside $A$ (those not contained in $A$),
postcompose each simplex with $f$, add coefficients of equal image simplices, and discard
simplices contained in $B$. This defines an additive map for any abelian coefficient group $G$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 118, §2.2, p. 153 and §3.A, p. 261, for maps of pairs. The formula
on these coordinate groups does not itself require $f(A)\subseteq B$. -/
@[expose] def push (f : X ⟶ Y) : (Outside A n →₀ G) →+ (Outside B n →₀ G) := by
  classical
  exact Finsupp.subtypeDomainAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom
    (fun σ : Outside A n => (TopCat.toSSet.map f).app _ σ.val))

open scoped Classical in
lemma push_apply (f : X ⟶ Y) (c : Outside A n →₀ G) (τ : Outside B n) :
    push A G n B f c τ = ∑ σ ∈ c.support with (TopCat.toSSet.map f).app _ σ.val = τ.val, c σ := by
  change Finsupp.mapDomain _ c τ.val = _
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]

private lemma restrict_single (τ : (TopCat.toSSet.obj Y) _⦋n⦌) (g : G) :
    Finsupp.subtypeDomain (fun σ => ¬ Set.range (Y.toSSetObjEquiv _ σ) ⊆ B)
      (Finsupp.single τ g) = term B G n τ g := by
  classical
  by_cases h : Set.range (Y.toSSetObjEquiv _ τ) ⊆ B
  · rw [term, dite_eq_left h]
    ext σ
    change Finsupp.single τ g σ.val = 0
    exact Finsupp.single_eq_of_ne (fun he => σ.property (he ▸ h))
  · rw [term, dite_eq_right h]
    ext σ
    change Finsupp.single τ g σ.val = Finsupp.single (⟨τ, h⟩ : Outside B n) g σ
    simp only [Finsupp.single_apply, Subtype.ext_iff]

private lemma leg_map {f : X ⟶ Y} (hf : Set.MapsTo f A B) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    leg A G n σ ≫ ((relativeSingularChainFunctor _ G).map φ).f n =
      leg B G n ((TopCat.toSSet.map f).app _ σ) := by
  intro φ
  have h := congrArg (fun m => HomologicalComplex.Hom.f m n)
    (relativeSingularChainQuotient_naturality _ G φ)
  change (seq A G).g.f n ≫ _ = (SSet.chainComplexMap (TopCat.toSSet.map f) G).f n ≫
    (seq B G).g.f n at h
  dsimp only [leg]
  erw [Category.assoc, h, ← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

lemma coordinate_push {f : X ⟶ Y} (hf : Set.MapsTo f A B) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    (coordinates A G n).inv ≫ ((relativeSingularChainFunctor _ G).map φ).f n ≫
        (coordinates B G n).hom = AddCommGrpCat.ofHom (push A G n B f) := by
  intro φ
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext
  intro σ g
  let τ := (TopCat.toSSet.map f).app _ σ.val
  change (toCoordinates B G n) (((relativeSingularChainFunctor _ G).map φ).f n
      (expand A G n (Finsupp.single σ g))) = (push A G n B f) (Finsupp.single σ g)
  rw [expand_single]
  have he := ConcreteCategory.congr_hom (leg_map A G n B hf σ.val) g
  change ((relativeSingularChainFunctor _ G).map φ).f n (leg A G n σ.val g) = leg B G n τ g at he
  rw [he]
  have ht := ConcreteCategory.congr_hom (leg_toCoordinates B G n τ) g
  refine ht.trans ?_
  change term B G n τ g = Finsupp.subtypeDomain _ (Finsupp.mapDomain _ (Finsupp.single σ g))
  rw [Finsupp.mapDomain_single]
  exact (restrict_single G n B τ g).symm

private def pushComponent (f : X ⟶ Y) : (seq A G).X₃.X n ⟶ (seq B G).X₃.X n :=
  (coordinates A G n).hom ≫ AddCommGrpCat.ofHom (push A G n B f) ≫ (coordinates B G n).inv

private lemma pushComponent_eq {f : X ⟶ Y} (hf : Set.MapsTo f A B) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    pushComponent A G n B f = ((relativeSingularChainFunctor _ G).map φ).f n := by
  intro φ
  dsimp only [pushComponent]
  rw [← coordinate_push A G n B hf]
  let a := coordinates A G n
  let b := coordinates B G n
  let m := ((relativeSingularChainFunctor _ G).map φ).f n
  change a.hom ≫ (a.inv ≫ m ≫ b.hom) ≫ b.inv = m
  rw [Category.assoc a.inv (m ≫ b.hom) b.inv, Category.assoc m b.hom b.inv,
    b.hom_inv_id, Category.comp_id, a.hom_inv_id_assoc]

private def pushChainMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) : (seq A G).X₃ ⟶ (seq B G).X₃ where
  f i := pushComponent A G i B f
  comm' i j _ := by
    rw [pushComponent_eq A G i B hf, pushComponent_eq A G j B hf]
    exact HomologicalComplex.Hom.comm _ _ _

/-- **Induced homomorphism on relative singular homology.**
Let $G$ be an abelian group, $A\subseteq X$ and $B\subseteq Y$ subspaces, and $f:X\to Y$ a
continuous map with $f(A)\subseteq B$. In degree $n\geq0$ the induced homomorphism from
$H_n(X,A;G)$ to $H_n(Y,B;G)$ is the map on homology of the relative chain map that sends
a finite sum $\sum_i g_i\sigma_i$ to $\sum_i g_i(f\circ\sigma_i)$ modulo the chains of $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Proposition 2.9, p. 111 and the discussion before Proposition 2.19,
p. 118; §2.2, pp. 153–154, for coefficients in an abelian group. -/
def inducedMap (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset A) ⟶
      (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset B) :=
  homologyMap (pushChainMap A G B f hf) n

lemma inducedMap_eq (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    let φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B :=
      TopPair.ofHom f (subspaceMap f hf) (subspaceMap_comp_subspaceIncl f hf)
    inducedMap A G n B f hf = (relativeSingularHomologyFunctor _ G n).map φ := by
  intro φ
  change homologyMap _ n = homologyMap ((relativeSingularChainFunctor _ G).map φ) n
  congr 1
  exact HomologicalComplex.hom_ext _ _ (fun i => pushComponent_eq A G i B hf)

end AlgebraicTopology.RelativeSimplexCoordinates
