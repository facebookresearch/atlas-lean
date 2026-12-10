/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.GoodPair
public import MathlibExt.AlgebraicTopology.SingularHomology.ReducedNatToInt

/-!
# The reduced singular homology of a good-pair quotient

We identify the canonical map from reduced to relative homology when the subspace is a point.
For a good pair this identifies the relative homology map of the collapse with an isomorphism
onto the reduced homology of the quotient.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 2.18,
  p. 118, and Proposition 2.22, p. 124. Page numbers here are those of that edition.
-/

@[expose] public section

open CategoryTheory Limits Set Topology

universe u

namespace AlgebraicTopology

variable (R : AddCommGrpCat.{u}) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_reducedToRelative_pointedPair (X : PointedTopCat.{u}) :
    IsIso ((reducedSingularHomologyι _ R n).app X.right ≫
      singularHomologyPairQuotientMap _ R (PointedTopCat.pointedPair.obj X) n) := by
  let P := PointedTopCat.pointedPair.obj X
  let E := singularHomologyIntData _ R
  let e := reducedSingularHomologyNatToIntObjIso _ R n X
  let t := (relativeSingularHomologyNatToIntIso _ R n).app P
  let i := (TopPair.HomologyTheoryData.IsExact.reducedToPointedH E (n : ℤ)).app X
  have hi : e.hom ≫ i = (reducedSingularHomologyι _ R n).app X.right ≫
      ((singularHomologyNatToIntIso _ R n).app P.fst).inv :=
    reducedSingularHomologyNatToIntObjIso_hom_comp_reducedToPointedH _ R n X
  have hj : i ≫ E.toRelative (n : ℤ) P = 𝟙 _ :=
    TopPair.HomologyTheoryData.IsExact.reducedToPointedH_app_comp_toRelative E (n : ℤ) X
  have ht : ((singularHomologyNatToIntIso _ R n).app P.fst).inv ≫
      E.toRelative (n : ℤ) P ≫ t.hom = singularHomologyPairQuotientMap _ R P n :=
    singularHomologyIntData_toRelative_natAgreement _ R n P
  change IsIso ((reducedSingularHomologyι _ R n).app X.right ≫
    singularHomologyPairQuotientMap _ R P n)
  rw [← ht, ← Category.assoc ((reducedSingularHomologyι _ R n).app X.right), ← hi,
    Category.assoc, ← Category.assoc i, hj, Category.id_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- **Reduced homology maps isomorphically to homology relative to a point.** For a point
$x$ of a space $X$, an abelian coefficient group $R$ and $n \ge 0$, the composite
$\widetilde H_n(X;R) \to H_n(X;R) \to H_n(X,\{x\};R)$ of inclusion and passage to
relative homology is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 2.18, p. 118, for the case of integer coefficients. -/
theorem isIso_reducedToRelative_singleton (X : TopCat.{u}) (x : X) :
    IsIso ((reducedSingularHomologyι _ R n).app X ≫
      singularHomologyPairQuotientMap _ R (TopPair.ofSubset {x}) n) := by
  let B : PointedTopCat := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit x))
  let P := PointedTopCat.pointedPair.obj B
  let Q := TopPair.ofSubset ({x} : Set X)
  let e : P ≅ Q := MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique PUnit ↥({x} : Set X)))
    (Iso.refl X) (by ext; rfl)
  have hf : ((singularHomologyFunctor _ n).obj R).map (TopPair.Hom.fst e.hom) =
      𝟙 (((singularHomologyFunctor _ n).obj R).obj X) :=
    ((singularHomologyFunctor _ n).obj R).map_id X
  have h := (singularHomologyPairQuotientMap_naturality _ R n e.hom).trans
    ((congrArg (fun f => f ≫ singularHomologyPairQuotientMap _ R Q n) hf).trans
      (Category.id_comp _))
  have : IsIso ((reducedSingularHomologyι _ R n).app X ≫
      singularHomologyPairQuotientMap _ R P n) := isIso_reducedToRelative_pointedPair R n B
  change IsIso ((reducedSingularHomologyι _ R n).app X ≫ singularHomologyPairQuotientMap _ R Q n)
  rw [← h, ← Category.assoc]
  infer_instance

/-- **The collapse of a good pair computes the reduced homology of its quotient.** Let
$(X,A)$ be a good pair: $A$ is nonempty, closed and a deformation retract of a neighborhood
in $X$. Let $q : X \to Y$ be a quotient map identifying two points exactly when they coincide
or both belong to $A$. Write $p=q(A)$ for the collapsed singleton.
In every degree $n \ge 0$, with integral coefficients, $q_* : H_n(X,A) \to H_n(Y,p)$ is an
isomorphism. There is an isomorphism $s : H_n(Y,p) \to \widetilde H_n(Y)$ whose inverse is
the canonical map through $H_n(Y)$, and $s\circ q_* : H_n(X,A) \to \widetilde H_n(Y)$
is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 2.22, p. 124. -/
theorem relativeSingularHomology_goodPair_quotient (n : ℕ) {X Y : TopCat.{0}} (q : X ⟶ Y)
    (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    let R := AddCommGrpCat.of ℤ
    let Q := TopPair.ofSubset (q '' A)
    let qStar := (relativeSingularHomologyFunctor _ R n).map
      (TopPair.ofSubsetHom q (mapsTo_image q A))
    IsIso qStar ∧ ∃ s : (relativeSingularHomologyFunctor _ R n).obj Q ≅
        reducedSingularHomology _ R n Y,
      s.inv = (reducedSingularHomologyι _ R n).app Y ≫ singularHomologyPairQuotientMap _ R Q n ∧
        IsIso (qStar ≫ s.hom) := by
  intro R Q qStar
  obtain ⟨a, ha⟩ := hA.1
  have himage : q '' A = {q a} := Set.Subset.antisymm
    (by rintro _ ⟨b, hb, rfl⟩; exact (hker b a).2 (Or.inr ⟨hb, ha⟩))
    (singleton_subset_iff.mpr ⟨a, ha, rfl⟩)
  let j := (reducedSingularHomologyι _ R n).app Y ≫ singularHomologyPairQuotientMap _ R Q n
  have : IsIso j := by
    dsimp only [j, Q]
    rw [himage]
    exact isIso_reducedToRelative_singleton R n Y (q a)
  have : IsIso qStar := isIso_relativeSingularHomologyℤ_map_collapse_of_isGoodPair n q hq hA hker
  exact ⟨inferInstance, (asIso j).symm, rfl, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_reducedToRelativeInt_singleton (z : ℤ) (Y : TopCat.{0}) (p : Y) :
    let E := singularHomologyIntData AddCommGrpCat.{0} (AddCommGrpCat.of ℤ)
    let B : PointedTopCat := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit p))
    IsIso ((TopPair.HomologyTheoryData.IsExact.reducedToPointedH E z).app B ≫
      E.toRelative z (TopPair.ofSubset {p})) := by
  intro E B
  let P := PointedTopCat.pointedPair.obj B
  let Q := TopPair.ofSubset ({p} : Set Y)
  let e : P ≅ Q := MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique PUnit ↥({p} : Set Y)))
    (Iso.refl Y) (by ext; rfl)
  have h := (E.toRelativeNatTrans z).naturality e.hom
  change (E.H z).map (𝟙 Y) ≫ E.toRelative z Q = E.toRelative z P ≫ (E.Hₚ z).map e.hom at h
  erw [(E.H z).map_id Y, Category.id_comp] at h
  change IsIso ((TopPair.HomologyTheoryData.IsExact.reducedToPointedH E z).app B ≫ E.toRelative z Q)
  rw [h, ← Category.assoc, TopPair.HomologyTheoryData.IsExact.reducedToPointedH_app_comp_toRelative,
    Category.id_comp]
  infer_instance

/-- **The homology of a good pair is the reduced homology of its quotient.** Let $A$ be a
nonempty closed subspace of $X$ that is a deformation retract of a neighborhood. Suppose
$q:X\to Y$ is a quotient map identifying precisely the points of $A$ with one another and
leaving every point outside $A$ in a singleton fiber. Write $p$ for the image of $A$.
In each integer degree $z$, with integer coefficients, the map of pairs induced by $q$ gives
an isomorphism $q_*:H_z(X,A)\to H_z(Y,\{p\})$. There is an isomorphism
$s:H_z(Y,\{p\})\to\widetilde H_z(Y)$ whose inverse is the reduced-to-absolute inclusion
followed by the absolute-to-relative map. The composite $s\circ q_*$ is an isomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Example 2.18, p. 118, and Proposition 2.22, p. 124. -/
theorem relativeSingularHomologyInt_goodPair_quotient (z : ℤ) {X Y : TopCat.{0}} (q : X ⟶ Y)
    (hq : IsQuotientMap q) {A : Set X} (hA : IsGoodPair A)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    let E := singularHomologyIntData AddCommGrpCat.{0} (AddCommGrpCat.of ℤ)
    let p := q hA.1.choose
    let B : PointedTopCat := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit p))
    let Q := TopPair.ofSubset (q '' A)
    let qStar := (E.Hₚ z).map (TopPair.ofSubsetHom q (mapsTo_image q A))
    IsIso qStar ∧ ∃ s : (E.Hₚ z).obj Q ≅ (E.reducedH z).obj B,
      s.inv = (TopPair.HomologyTheoryData.IsExact.reducedToPointedH E z).app B ≫ E.toRelative z Q ∧
        IsIso (qStar ≫ s.hom) := by
  intro E p B Q qStar
  have himage : q '' A = {p} := Set.Subset.antisymm
    (by rintro _ ⟨b, hb, rfl⟩; exact (hker b _).2 (Or.inr ⟨hb, hA.1.choose_spec⟩))
    (singleton_subset_iff.mpr ⟨_, hA.1.choose_spec, rfl⟩)
  let j := (TopPair.HomologyTheoryData.IsExact.reducedToPointedH E z).app B ≫ E.toRelative z Q
  have : IsIso j := by
    dsimp only [j, Q]
    rw [himage]
    exact isIso_reducedToRelativeInt_singleton z Y p
  have : IsIso qStar := E.isIso_map_collapse_of_isGoodPair z q hq hA hker
  exact ⟨inferInstance, (asIso j).symm, rfl, inferInstance⟩

end AlgebraicTopology
