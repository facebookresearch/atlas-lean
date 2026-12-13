/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.Topology.Category.TopPair.Range

/-!
# Local singular homology of Euclidean open sets

For the pair consisting of a Euclidean open set and the complement of one of its points,
relative homology detects the ambient dimension. The zero-dimensional case has empty subspace.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Theorem 2.26 and its proof, p. 126, and Corollary 2.14, p. 114.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits ZeroObject Metric Set ContinuousMap

namespace AlgebraicTopology

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def punctureSphereEquiv (m : ℕ) (x : Eucl (m + 1)) :
    ({x}ᶜ : Set (Eucl (m + 1))) ≃ₕ TopCat.sphere.{0} m := by
  let E := Eucl (m + 1)
  let S := sphere (0 : E) 1
  let tr : ({x}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) :=
    (Homeomorph.subRight x).subtype (fun y => by
      change y ≠ x ↔ y - x ≠ 0
      exact not_congr sub_eq_zero.symm)
  have : ContractibleSpace (Ioi (0 : ℝ)) := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  let e := tr.trans (homeomorphUnitSphereProd E)
  exact e.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl S).prodCongr
    (ContractibleSpace.hequiv_unit (Ioi (0 : ℝ))).some).trans
    ((Homeomorph.prodUnique S Unit).trans Homeomorph.ulift.symm).toHomotopyEquiv)

private noncomputable def euclideanPunctureHomologyIso (G : AddCommGrpCat.{0}) (n k : ℕ)
    (x : Eucl n) :
    (relativeSingularHomologyFunctor _ G k).obj
        (TopPair.ofSubset (X := TopCat.of (Eucl n)) ({x}ᶜ : Set (Eucl n))) ≅
      (if k = n then G else 0) := by
  cases n with
  | zero =>
    let P := TopPair.ofSubset (X := TopCat.of (Eucl 0)) ({x}ᶜ : Set (Eucl 0))
    have : IsEmpty P.snd := ⟨fun y => y.property (Subsingleton.elim y.val x)⟩
    let e := (singularHomologyEmptyPairObjIso _ G P k).symm
    by_cases hk : k = 0
    · subst k
      simp only [ite_true]
      exact e ≪≫ singularHomologyZeroIso_of_contractible _ G (Eucl 0)
    · rw [ite_eq_right hk]
      exact e ≪≫ (isZero_singularHomology_of_contractible _ G k hk (Eucl 0)).isoZero
  | succ m =>
    let P := TopPair.ofSubset (X := TopCat.of (Eucl (m + 1))) ({x}ᶜ : Set (Eucl (m + 1)))
    have : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace (Eucl (m + 1)))
    let e := punctureSphereEquiv m x
    cases k with
    | zero =>
      simp only [Nat.zero_ne_add_one, ite_false]
      have hne : Nonempty P.snd := ⟨e.invFun (ULift.up (northPt m))⟩
      exact (isZero_relativeSingularHomologyZero_of_pathConnectedSpace _ G P hne).isoZero
    | succ j =>
      let a := relativeSingularHomologyReducedIsoOfContractibleAmbient _ G P j
      let b : reducedSingularHomology _ G j P.snd ≅
          reducedSingularHomology _ G j (TopCat.sphere m) :=
        reducedSingularHomologyMapIso _ j (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)
          e.left_inv.some e.right_inv.some G
      by_cases h : j = m
      · subst j
        rw [ite_eq_left rfl]
        exact a ≪≫ b ≪≫ reducedSphereHomologyIso G m
      · rw [ite_eq_right (by omega)]
        exact a ≪≫ b ≪≫ (isZero_reducedSphereHomology_of_ne G m j h).isoZero

/-- **Local homology of an open subset of Euclidean space.** For $n,k\ge 0$, an open subset
$U\subseteq\mathbb R^n$, a point $x\in U$, and any abelian coefficient group $G$, the relative
singular homology group $H_k(U,U\setminus\{x\};G)$ is isomorphic to $G$ if $k=n$ and is
trivial otherwise. This includes $n=0$, when a neighborhood of a point is a singleton.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, proof of Theorem 2.26, p. 126, for integer coefficients. -/
noncomputable def openEuclideanLocalHomologyIso (G : AddCommGrpCat.{0}) (n k : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (x : U) :
    (relativeSingularHomologyFunctor _ G k).obj
        (TopPair.ofSubset (X := TopCat.of U) ({x}ᶜ : Set U)) ≅
      (if k = n then G else 0) := by
  let X := TopCat.of (Eucl n)
  let A : Set X := {(x : Eucl n)}ᶜ
  let P := excisionSourcePair X A U
  have hr : range P.map = ({x}ᶜ : Set U) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩ h
      exact z.property.1 (congrArg Subtype.val h)
    · intro h
      exact ⟨⟨y.val, (fun he => h (Subtype.ext he)), y.property⟩, rfl⟩
  let e : TopPair.ofSubset (X := TopCat.of U) ({x}ᶜ : Set U) ≅ P :=
    (eqToIso (congrArg (TopPair.ofSubset (X := TopCat.of U)) hr.symm)) ≪≫ (TopPair.rangeIso P).symm
  have hc : (univ : Set X) ⊆ interior A ∪ interior U := by
    rw [show interior A = A from isOpen_compl_singleton.interior_eq, hU.interior_eq]
    intro y _
    by_cases h : y = (x : Eucl n)
    · exact Or.inr (h ▸ x.property)
    · exact Or.inl h
  exact (relativeSingularHomologyFunctor AddCommGrpCat G k).mapIso e ≪≫
    excisionHomologyIso X A U G hc k ≪≫ euclideanPunctureHomologyIso G n k x

end AlgebraicTopology
