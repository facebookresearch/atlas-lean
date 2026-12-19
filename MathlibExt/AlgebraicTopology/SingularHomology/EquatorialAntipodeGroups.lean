/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.EquatorialFoldSplitting
public import MathlibExt.AlgebraicTopology.SingularHomology.ProjectiveHemisphereGroups
import Mathlib.Tactic

/-! # Integral homology of spheres folded on their equator -/
noncomputable section
open AlgebraicTopology CategoryTheory CategoryTheory.Limits ZeroObject Topology Metric
open scoped LinearAlgebra.Projectivization
namespace EquatorialAntipodes

local notation "S" d => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "P" d => ℙ ℝ (Fin (d + 1) → ℝ)
private def zeroValue (d : ℕ) (hd : 0 < d) :
    singularHomologyℤ 0 (TopCat.of (Space d)) ≅ AddCommGrpCat.of ℤ := by
  have : PathConnectedSpace (ULift.{0} (S d)) := pathConnectedSpace_sphere.{0} d hd.ne'
  have : PathConnectedSpace (S d) :=
    (Homeomorph.ulift : ULift.{0}
    (S d) ≃ₜ S d).surjective.pathConnectedSpace Homeomorph.ulift.continuous
  have : PathConnectedSpace (Space d) :=
    (quotient_map d).surjective.pathConnectedSpace (project d).continuous
  let f := TopCat.isTerminalPUnit.from (TopCat.of (Space d))
  have hf := TopCat.isIso_singularHomologyMap_zero_of_pathConnected f (AddCommGrpCat.of ℤ)
  exact @asIso _ _ _ _ ((singularHomologyℤFunctor 0).map f) hf ≪≫ singularHomologyℤPUnitZeroIso
private def parts (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    singularHomologyℤ k (TopCat.of (Space d)) ≅ singularHomologyℤ k (TopCat.of (P d)) ⊞
      (if k = d then AddCommGrpCat.of ℤ else 0) := by
  let a := (marked_split d k hd hk).choose
  let b : singularHomologyℤ k (TopCat.of (S d)) ≅ (if k = d then AddCommGrpCat.of ℤ else 0) :=
    (singularHomologyℤFunctor k).mapIso (TopCat.isoOfHomeo Homeomorph.ulift.symm) ≪≫
      singularHomologySphereIntegralIso d k ≪≫ eqToIso (by simp [hd.ne', hk.ne'])
  exact a.symm.toAddCommGrpIso ≪≫ (AddCommGrpCat.biprodIsoProd _ _).symm ≪≫
    biprod.mapIso (Iso.refl _) b
private def away (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (ne : k ≠ d) :
    singularHomologyℤ k (TopCat.of (Space d)) ≅ singularHomologyℤ k (TopCat.of (P d)) := by
  let e := parts d k hd hk
  have z : IsZero (if k = d then AddCommGrpCat.of ℤ else 0) := by
    rw [ite_eq_right ne]; exact isZero_zero _
  exact e ≪≫ (isoBiprodZero z).symm

/-- **Homology of the two-sphere with equatorial antipodes identified.**
Only the equatorial points are paired. The integral singular homology groups of the
quotient are $\mathbb Z$ in degrees zero and two, $\mathbb Z/2$ in degree one, and zero
in every higher degree.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156 (two-sphere clause). -/
public def two_groups (k : ℕ) : singularHomologyℤ k (TopCat.of (Space 2)) ≅
    (if k = 0 ∨ k = 2 then AddCommGrpCat.of ℤ else if k = 1 then AddCommGrpCat.of
      (ZMod 2) else 0) := by
  by_cases h0 : k = 0
  · subst k; simpa using zeroValue 2 (by decide)
  by_cases h2 : k = 2
  · subst k; let v :=
    parts 2 2 (by decide) (by decide) ≪≫ biprod.mapIso (plane_groups 2) (Iso.refl _)
    have e : singularHomologyℤ 2 (TopCat.of (Space 2)) ≅
      (0 : AddCommGrpCat.{0}) ⊞ AddCommGrpCat.of ℤ := by simpa using v
    simpa using e ≪≫ (isoZeroBiprod (isZero_zero _)).symm
  simpa [h0, h2] using away 2 k (by decide) (Nat.pos_of_ne_zero h0) h2 ≪≫ plane_groups k

/-- **Homology of the three-sphere with equatorial antipodes identified.**
Only the equatorial points are paired. The quotient has integral singular homology
$\mathbb Z$ in degree zero, $\mathbb Z/2$ in degree one, and $\mathbb Z^2$ in degree
three. The degree-two group and all groups above degree three vanish.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156 (three-sphere clause). -/
public def threeSphere_groups (k : ℕ) : singularHomologyℤ k (TopCat.of (Space 3)) ≅
    (if k = 0 then AddCommGrpCat.of ℤ else if k = 1 then AddCommGrpCat.of (ZMod 2)
     else if k = 3 then AddCommGrpCat.of (ℤ × ℤ) else 0) := by
  by_cases h0 : k = 0
  · subst k; simpa using zeroValue 3 (by decide)
  by_cases h3 : k = 3
  · subst k; let v :=
    parts 3 3 (by decide) (by decide) ≪≫ biprod.mapIso (three_groups 3) (Iso.refl _)
    have e : singularHomologyℤ 3 (TopCat.of
      (Space 3)) ≅ AddCommGrpCat.of ℤ ⊞ AddCommGrpCat.of ℤ := by simpa using v
    simpa using e ≪≫ AddCommGrpCat.biprodIsoProd _ _
  simpa [h0, h3] using away 3 k (by decide) (Nat.pos_of_ne_zero h0) h3 ≪≫ three_groups k

end EquatorialAntipodes
end
