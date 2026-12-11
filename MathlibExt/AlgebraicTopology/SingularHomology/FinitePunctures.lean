/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomologyCoproducts
public import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Data.Set.Lattice.Disjoint

/-!
# Relative singular homology at finitely many punctures

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Proposition 2.30 and its proof, pp. 135–136. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set Topology Function

universe u

namespace AlgebraicTopology

variable {X : TopCat.{u}} {I : Type u}

private def unionIso (U : I → Set X) (V : Set X) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (he : (⋃ i, U i) = V) :
    (∐ fun i => TopCat.of (U i)) ≅ TopCat.of V :=
  let e := Equiv.ofBijective (sigmaToiUnion U) (sigmaToiUnion_bijective U hd)
  let h := e.toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => continuous_inclusion (subset_iUnion U i))
    (isOpenMap_sigma.mpr fun i => (ho i).isOpenMap_inclusion (subset_iUnion U i))
  TopCat.sigmaIsoSigma.{u,u} (fun i => TopCat.of (U i)) ≪≫
    TopCat.isoOfHomeo (h.trans (Homeomorph.setCongr he))

private theorem unionIso_leg (U : I → Set X) (V : Set X) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (he : (⋃ i, U i) = V) (i : I) :
    Sigma.ι (fun j => TopCat.of (U j)) i ≫ (unionIso U V ho hd he).hom =
      TopCat.subspaceInclOfSubset (he ▸ subset_iUnion U i) := by
  rw [unionIso, Iso.trans_hom, TopCat.sigmaIsoSigma_hom_ι_assoc]
  rfl

private def unionPairIso (A : Set X) (U : I → Set X) (hA : IsOpen A) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) :
    TopPair.sigma.{u,u} (fun i => excisionSourcePair X A (U i)) ≅
      excisionSourcePair X A (⋃ i, U i) := by
  let B := ⋃ i, U i
  let P := fun i => excisionSourcePair X A (U i)
  let E := unionIso U B ho hd rfl
  let D := unionIso (fun i => A ∩ U i) (A ∩ B) (fun i => hA.inter (ho i))
    (fun i j h => (hd h).mono inter_subset_right inter_subset_right) (inter_iUnion A U).symm
  refine MorphismProperty.Arrow.isoMk D E ?_
  apply Sigma.hom_ext
  intro i
  change Sigma.ι (fun j => TopCat.of ↥(A ∩ U j)) i ≫ D.hom ≫ _ =
    Sigma.ι (fun j => (P j).snd) i ≫ Limits.Sigma.map (fun j => (P j).map) ≫ E.hom
  dsimp only [D, E]
  erw [← Category.assoc, unionIso_leg, ← Category.assoc, Sigma.ι_map, Category.assoc, unionIso_leg]
  rfl

private theorem unionPairIso_leg (A : Set X) (U : I → Set X) (hA : IsOpen A)
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (i : I) :
    TopPair.sigmaι.{u,u} (fun j => excisionSourcePair X A (U j)) i ≫
      (unionPairIso A U hA ho hd).hom ≫ excisionTopPairHom X A (⋃ j, U j) =
        excisionTopPairHom X A (U i) := by
  apply MorphismProperty.Arrow.Hom.ext
  · change Sigma.ι _ i ≫ (unionIso (fun j => A ∩ U j) (A ∩ ⋃ j, U j)
      (fun j => hA.inter (ho j)) (fun j l h => (hd h).mono inter_subset_right inter_subset_right)
      (inter_iUnion A U).symm).hom ≫ _ = _
    erw [← Category.assoc, unionIso_leg]
    rfl
  · change Sigma.ι _ i ≫ (unionIso U (⋃ j, U j) ho hd rfl).hom ≫ _ = _
    erw [← Category.assoc, unionIso_leg]
    rfl

/-- **Disjoint open neighborhoods give a direct sum in relative homology.** Let $A$ be open
in a space $X$, and let $(U_i)$ be a pairwise disjoint family of open sets whose union contains
$X\setminus A$. For an abelian coefficient group $G$ and $n\ge0$, the inclusions of pairs
induce an isomorphism $\bigoplus_i H_n(U_i,A\cap U_i;G)\cong H_n(X,A;G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Proposition 2.30, p. 136, for disjoint neighborhoods of a finite
fiber on a sphere. The general open-cover and coefficient formulation is derived here. -/
def disjointOpenExcisionIso (A : Set X) (U : I → Set X) (hA : IsOpen A)
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hc : Aᶜ ⊆ ⋃ i, U i) (G : AddCommGrpCat.{u}) (n : ℕ) :
    (∐ fun i => (relativeSingularHomologyFunctor _ G n).obj (excisionSourcePair X A (U i))) ≅
      (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset A) := by
  have cover : (univ : Set X) ⊆ interior A ∪ interior (⋃ i, U i) := by
    rw [hA.interior_eq, (isOpen_iUnion ho).interior_eq]
    exact fun _ _ => or_iff_not_imp_left.mpr (fun hx => hc hx)
  exact relativeSingularHomologySigmaIso (fun i => excisionSourcePair X A (U i)) G n ≪≫
    (relativeSingularHomologyFunctor _ G n).mapIso (unionPairIso A U hA ho hd) ≪≫
    excisionHomologyIso X A (⋃ i, U i) G cover n

@[reassoc] theorem disjointOpenExcisionIso_ι (A : Set X) (U : I → Set X) (hA : IsOpen A)
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hc : Aᶜ ⊆ ⋃ i, U i) (G : AddCommGrpCat.{u}) (n : ℕ) (i : I) :
    Sigma.ι _ i ≫ (disjointOpenExcisionIso A U hA ho hd hc G n).hom =
      (relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom X A (U i)) := by
  let F : TopPair.{u} ⥤ AddCommGrpCat.{u} := relativeSingularHomologyFunctor _ G n
  let P := fun j => excisionSourcePair X A (U j)
  change Sigma.ι (fun j => F.obj (P j)) i ≫ (relativeSingularHomologySigmaIso P G n).hom ≫
    F.map (unionPairIso A U hA ho hd).hom ≫ F.map (excisionTopPairHom X A (⋃ j, U j)) = _
  rw [← Category.assoc, relativeSingularHomologySigmaIso_hom_ι]
  change F.map (TopPair.sigmaι.{u,u} P i) ≫ F.map _ ≫ F.map _ = _
  rw [← F.map_comp, ← F.map_comp, unionPairIso_leg]

/-- **Forgetting punctures gives a map of pairs.** For a subset $S$ of a topological space $X$
and $x\in S$, the identity on $X$ and the inclusion of complements give a map of pairs
$(X,X\setminus S)\to(X,X\setminus\{x\})$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Proposition 2.30, p. 136, for the projections at a finite fiber. -/
@[expose] def forgetOtherPunctures (S : Set X) (x : S) :
    TopPair.ofSubset Sᶜ ⟶ TopPair.ofSubset ({x.val}ᶜ : Set X) :=
  TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr
    (singleton_subset_iff.mpr x.property))) (by ext; rfl)

private abbrev H (G : AddCommGrpCat.{u}) (n : ℕ) : TopPair.{u} ⥤ AddCommGrpCat.{u} :=
  relativeSingularHomologyFunctor _ G n

private theorem diagonal_zero (Y : TopCat.{u}) (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsZero ((H G n).obj (TopPair.diag.obj Y)) := by
  let K := (singularChainComplexFunctor AddCommGrpCat.{u}).obj G
  have hz : IsZero ((relativeSingularChainFunctor _ G).obj (TopPair.diag.obj Y)) := by
    change IsZero (cokernel (K.map (𝟙 Y)))
    rw [K.map_id]
    exact isZero_cokernel_of_epi _
  exact (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map_isZero hz

private theorem off_diagonal (S : Set X) (U : Set X) (j : S) (hj : j.val ∉ U)
    (G : AddCommGrpCat.{u}) (n : ℕ) :
    (H G n).map (excisionTopPairHom X Sᶜ U) ≫ (H G n).map (forgetOtherPunctures S j) = 0 := by
  let P := excisionSourcePair X Sᶜ U
  let Y := TopCat.of U
  let a : P ⟶ TopPair.diag.obj Y := TopPair.ofHom (𝟙 Y) P.map (by ext; rfl)
  have hU : U ⊆ ({j.val}ᶜ : Set X) := fun _ hz h => hj (h ▸ hz)
  let b : TopPair.diag.obj Y ⟶ TopPair.ofSubset ({j.val}ᶜ : Set X) :=
    TopPair.ofHom (TopCat.subspaceIncl U) (TopCat.subspaceInclOfSubset hU) (by ext; rfl)
  have he : excisionTopPairHom X Sᶜ U ≫ forgetOtherPunctures S j = a ≫ b := by ext <;> rfl
  erw [← (H G n).map_comp, he, (H G n).map_comp,
    (diagonal_zero Y G n).eq_zero_of_src ((H G n).map b), comp_zero]

theorem isIso_isolatingPunctureMap [T1Space X] (S U : Set X) (i : S) (ho : IsOpen U)
    (hm : i.val ∈ U) (honly : ∀ z : S, z.val ∈ U → z = i) (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsIso ((relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom X Sᶜ U) ≫
      (relativeSingularHomologyFunctor _ G n).map (forgetOtherPunctures S i)) := by
  let A := ({i.val}ᶜ : Set X)
  have eq : Sᶜ ∩ U = A ∩ U := by
    ext z
    constructor
    · rintro ⟨hz, hu⟩
      exact ⟨fun h => hz (h.symm ▸ i.property), hu⟩
    · rintro ⟨hz, hu⟩
      exact ⟨fun h => hz (congrArg Subtype.val (honly ⟨z, h⟩ hu)), hu⟩
  let e : excisionSourcePair X Sᶜ U ≅ excisionSourcePair X A U :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo (Homeomorph.setCongr eq)) (Iso.refl _) (by
      ext; rfl)
  have w : excisionTopPairHom X Sᶜ U ≫ forgetOtherPunctures S i =
      e.hom ≫ excisionTopPairHom X A U := by ext <;> rfl
  have hc : (univ : Set X) ⊆ interior A ∪ interior U := by
    rw [show interior A = A from isClosed_singleton.isOpen_compl.interior_eq, ho.interior_eq]
    intro z _
    by_cases h : z = i.val
    · exact Or.inr (h.symm ▸ hm)
    · exact Or.inl h
  have : IsIso ((H G n).map (excisionTopPairHom X A U)) := isIso_excisionHomologyMap X A U G hc n
  erw [← (H G n).map_comp, w, (H G n).map_comp]
  exact (((H G n).mapIso e) ≪≫ asIso ((H G n).map (excisionTopPairHom X A U))).isIso_hom

/-- **Homology at a finite set of points splits by restriction to the individual points.**
Let $S$ be a finite subset of a Hausdorff space $X$, let $G$ be an abelian coefficient group,
and let $n\ge0$. The inclusions $(X,X\setminus S)\to(X,X\setminus\{x\})$ for $x\in S$
identify $H_n(X,X\setminus S;G)$ with the direct sum of the groups
$H_n(X,X\setminus\{x\};G)$. Each inclusion induces the corresponding coordinate projection.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Proposition 2.30, p. 136, for the top integral homology of a
sphere at a finite fiber. The Hausdorff-space formulation in every degree is derived here. -/
def finitePunctureIso [T2Space X] (S : Set X) [Finite S] (G : AddCommGrpCat.{u}) (n : ℕ) :
    (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset Sᶜ) ≅
      ⨁ fun x : S => (relativeSingularHomologyFunctor _ G n).obj
        (TopPair.ofSubset ({x.val}ᶜ : Set X)) := by
  classical
  let F := H G n
  let L := fun x : S => F.obj (TopPair.ofSubset ({x.val}ᶜ : Set X))
  let p := fun x : S => F.map (forgetOtherPunctures S x)
  let T := biproduct.lift p
  suffices IsIso T from asIso T
  have hs : S.Finite := Set.toFinite S
  obtain ⟨V, hv, hdis⟩ := hs.t2_separation
  let U := fun x : S => V x.val
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := fun i j h =>
    hdis i.property j.property (fun e => h (Subtype.ext e))
  have ho (i : S) : IsOpen (U i) := (hv i.val).2
  have hm (i : S) : i.val ∈ U i := (hv i.val).1
  have cover : (Sᶜ)ᶜ ⊆ ⋃ i, U i := by
    rw [compl_compl]
    exact fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩
  let P := fun i : S => excisionSourcePair X Sᶜ (U i)
  let E := (biproduct.isoCoproduct (fun i => F.obj (P i))) ≪≫
    disjointOpenExcisionIso Sᶜ U hs.isClosed.isOpen_compl ho hd cover G n
  let a (i : S) : F.obj (P i) ⟶ F.obj (TopPair.ofSubset Sᶜ) :=
    F.map (excisionTopPairHom X Sᶜ (U i))
  have leg (i : S) : biproduct.ι _ i ≫ E.hom = a i := by
    dsimp only [E, Iso.trans_hom]
    rw [biproduct.isoCoproduct_hom, biproduct.ι_desc_assoc]
    exact disjointOpenExcisionIso_ι _ _ _ _ _ _ _ _ _
  let d (i : S) : F.obj (P i) ≅ L i :=
    have : IsIso (a i ≫ p i) := isIso_isolatingPunctureMap S (U i) i (ho i) (hm i)
      (fun j hj => by_contra fun h => Set.disjoint_left.mp (hd h) (hm j) hj) G n
    asIso (a i ≫ p i)
  have w : E.hom ≫ T = (biproduct.mapIso d).hom := by
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    simp only [← Category.assoc, leg]
    change (a i ≫ biproduct.lift p) ≫ biproduct.π L j = _
    rw [Category.assoc, biproduct.lift_π]
    change a i ≫ p j = (biproduct.ι _ i ≫ biproduct.map (fun l => (d l).hom)) ≫ biproduct.π L j
    rw [biproduct.ι_map, Category.assoc]
    by_cases he : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.comp_id]
      rfl
    · rw [biproduct.ι_π_ne _ he, comp_zero]
      exact off_diagonal S (U i) j (fun hj => Set.disjoint_left.mp (hd he) hj (hm j)) G n
  have hw : T = E.inv ≫ (biproduct.mapIso d).hom := (Iso.eq_inv_comp E).mpr w
  rw [hw]
  infer_instance

@[reassoc] theorem finitePunctureIso_hom_π [T2Space X] (S : Set X) [Finite S]
    (G : AddCommGrpCat.{u}) (n : ℕ) (x : S) :
    (finitePunctureIso S G n).hom ≫ biproduct.π _ x =
      (relativeSingularHomologyFunctor _ G n).map (forgetOtherPunctures S x) :=
  biproduct.lift_π _ _

/-- **An isolating neighborhood computes one local homology summand.** Let $S$ be a subset
of a space $X$ in which points are closed. Suppose $U$ is open and $U\cap S=\{x\}$.
For any abelian group $G$ and $n\ge0$, inclusion induces an isomorphism from
$H_n(U,U\setminus S;G)$ to $H_n(X,X\setminus\{x\};G)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, proof of Proposition 2.30, p. 136, for separating one point of a finite
sphere fiber. The generality of the ambient space and coefficients is derived here. -/
@[expose] def isolatingPunctureIso [T1Space X] (S U : Set X) (i : S) (ho : IsOpen U)
    (hm : i.val ∈ U) (honly : ∀ z : S, z.val ∈ U → z = i) (G : AddCommGrpCat.{u}) (n : ℕ) :
    (relativeSingularHomologyFunctor _ G n).obj (excisionSourcePair X Sᶜ U) ≅
      (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset ({i.val}ᶜ : Set X)) :=
  @asIso _ _ _ _ _ (isIso_isolatingPunctureMap S U i ho hm honly G n)

@[simp] theorem isolatingPunctureIso_hom [T1Space X] (S U : Set X) (i : S) (ho : IsOpen U)
    (hm : i.val ∈ U) (honly : ∀ z : S, z.val ∈ U → z = i) (G : AddCommGrpCat.{u}) (n : ℕ) :
    (isolatingPunctureIso S U i ho hm honly G n).hom =
      (relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom X Sᶜ U) ≫
        (relativeSingularHomologyFunctor _ G n).map (forgetOtherPunctures S i) := rfl

theorem isolatingPunctureIso_hom_ι [T2Space X] (S U : Set X) [Finite S] (i : S)
    (ho : IsOpen U) (hm : i.val ∈ U) (honly : ∀ z : S, z.val ∈ U → z = i)
    (G : AddCommGrpCat.{u}) (n : ℕ) :
    (isolatingPunctureIso S U i ho hm honly G n).hom ≫ biproduct.ι (fun j : S =>
      (relativeSingularHomologyFunctor _ G n).obj (TopPair.ofSubset ({j.val}ᶜ : Set X))) i =
      (relativeSingularHomologyFunctor _ G n).map (excisionTopPairHom X Sᶜ U) ≫
        (finitePunctureIso S G n).hom := by
  let F : TopPair.{u} ⥤ AddCommGrpCat.{u} := H G n
  let L := fun j : S => F.obj (TopPair.ofSubset ({j.val}ᶜ : Set X))
  let a : F.obj (excisionSourcePair X Sᶜ U) ⟶ F.obj (TopPair.ofSubset Sᶜ) :=
    F.map (excisionTopPairHom X Sᶜ U)
  let p := fun j : S => F.map (forgetOtherPunctures S j)
  change (a ≫ p i) ≫ biproduct.ι L i = a ≫ biproduct.lift p
  apply biproduct.hom_ext (f := L)
  intro j
  rw [Category.assoc (a ≫ p i), Category.assoc a (biproduct.lift p), biproduct.lift_π p j]
  by_cases h : i = j
  · subst j; rw [biproduct.ι_π_self, Category.comp_id]
  · rw [biproduct.ι_π_ne L h, comp_zero]
    exact (off_diagonal S U j (fun hj => h (honly j hj).symm) G n).symm

end AlgebraicTopology
