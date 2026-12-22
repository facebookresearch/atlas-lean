/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Complements of two distinct points in a sphere

The complement of an embedded zero-sphere is a cylinder. Stereographic projection from one
of the deleted points puts the other in Euclidean space; translating that point to the origin
and using polar coordinates gives the cylinder and hence the reduced homology calculation.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.B,
  Proposition 2B.1(b), p. 169, and the zero-sphere case of its proof, p. 170.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits ZeroObject Set Metric ContinuousMap

namespace AlgebraicTopology

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **A sphere minus two distinct points is a cylinder.** For $n\ge 0$ and any two distinct
points $v,w\in S^{n+1}$, the complement $S^{n+1}\setminus\{v,w\}$ is homeomorphic to
$S^n\times\mathbb R$. The punctures need not be antipodal.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, proof of Proposition 2B.1(b), p. 170, case of an embedded zero-sphere. -/
noncomputable def twicePuncturedSphereHomeomorph (n : ℕ) (v w : TopCat.sphere.{0} (n + 1))
    (h : v ≠ w) : ({v, w}ᶜ : Set (TopCat.sphere (n + 1))) ≃ₜ (TopCat.sphere.{0} n × ℝ) := by
  let S := TopCat.sphere.{0} (n + 1)
  let A : Set S := {v}ᶜ
  let B : Set S := {v, w}ᶜ
  let w' : A := ⟨w, h.symm⟩
  have hBA : B ⊆ range (Subtype.val : A → S) := by
    intro z hz
    exact ⟨⟨z, fun hv => hz (Or.inl hv)⟩, rfl⟩
  have hpre : (Subtype.val : A → S) ⁻¹' B = {w'}ᶜ := by
    ext z
    change ¬(z.val = v ∨ z.val = w) ↔ z ≠ w'
    have hv : z.val ≠ v := z.property
    simp only [hv, false_or]
    change z.val ≠ w'.val ↔ z ≠ w'
    exact not_congr Subtype.val_injective.eq_iff
  let e₀ := (Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hBA).symm.trans
    (Homeomorph.setCongr hpre)
  let E := Eucl (n + 1)
  have : Fact (Module.finrank ℝ (Eucl (n + 1 + 1)) = n + 1 + 1) := ⟨by simp [Eucl]⟩
  let s := stereographic' (n + 1) v.down
  let e : A ≃ₜ E := (uliftComplHomeomorph v.down).trans <|
    (Homeomorph.setCongr (stereographic'_source v.down).symm).trans <|
    s.toHomeomorphSourceTarget.trans <| (Homeomorph.setCongr (stereographic'_target v.down)).trans
      (Homeomorph.Set.univ E)
  let t := e.trans (Homeomorph.subRight (e w'))
  let e₁ : ({w'}ᶜ : Set A) ≃ₜ ({0}ᶜ : Set E) := t.subtype fun z => by
    change z ≠ w' ↔ e z - e w' ≠ 0
    exact not_congr (sub_eq_zero.trans e.injective.eq_iff).symm
  exact e₀.trans <| e₁.trans <| (homeomorphUnitSphereProd E).trans
    (Homeomorph.ulift.symm.prodCongr Real.expOrderIso.symm.toHomeomorph)

/-- **Reduced homology of a sphere minus two points.** Let $v,w$ be distinct points of
$S^{n+1}$, with $n\ge 0$. For any abelian coefficient group $G$, the degree-$k$ reduced
singular homology of $S^{n+1}\setminus\{v,w\}$ is isomorphic to $G$ if $k=n$ and is zero
in all other nonnegative degrees. In particular, the formula includes reduced degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Proposition 2B.1(b), p. 169, for integral coefficients and an embedded
zero-sphere. -/
noncomputable def twicePuncturedSphereReducedHomologyIso (G : AddCommGrpCat.{0}) (n k : ℕ)
    (v w : TopCat.sphere.{0} (n + 1)) (h : v ≠ w) :
    reducedSingularHomology AddCommGrpCat G k (TopCat.of ({v, w}ᶜ : Set (TopCat.sphere (n + 1)))) ≅
      (if k = n then G else 0) := by
  let S := TopCat.sphere.{0} n
  let e := (twicePuncturedSphereHomeomorph n v w h).toHomotopyEquiv.trans <|
    ((ContinuousMap.HomotopyEquiv.refl S).prodCongr (ContractibleSpace.hequiv_unit ℝ).some).trans
      (Homeomorph.prodUnique S Unit).toHomotopyEquiv
  let a := reducedSingularHomologyMapIso AddCommGrpCat k (TopCat.ofHom e.toFun)
    (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some G
  by_cases hk : k = n
  · subst k
    rw [ite_eq_left rfl]
    exact a ≪≫ reducedSphereHomologyIso G n
  · rw [ite_eq_right hk]
    exact a ≪≫ (isZero_reducedSphereHomology_of_ne G n k hk).isoZero

end AlgebraicTopology
