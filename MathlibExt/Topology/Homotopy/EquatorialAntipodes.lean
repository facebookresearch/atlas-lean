/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-! # Antipodal identifications restricted to a sphere's equator -/
noncomputable section
open Set Metric Function Topology
namespace EquatorialAntipodes

public def height (d : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) :=
  ⟨fun p ↦ p.val (Fin.last d), (EuclideanSpace.proj (Fin.last d)).continuous.comp
    continuous_subtype_val⟩

@[simp] public theorem height_apply (d : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    height d x = x.val (Fin.last d) := by unfold height; rfl

public def equatorRelation (d : ℕ) : Setoid (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) where
  r x y := x = y ∨ height d x = 0 ∧ y = -x
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    rintro x y (rfl | ⟨h, rfl⟩)
    · exact Or.inl rfl
    · right; refine ⟨?_, (neg_neg x).symm⟩
      change -(x.val (Fin.last d)) = 0; exact neg_eq_zero.mpr h, by
    rintro x y z (rfl | ⟨h, rfl⟩) e
    · exact e
    · rcases e with rfl | ⟨_, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl (neg_neg x).symm⟩

/-- **The sphere with antipodal pairs identified only on the equator.**
A point of nonzero last coordinate is left alone. At last coordinate zero the class of a
point consists of it and its antipode. The space has the quotient topology.

Source: The quotient in dimensions two and three is defined in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156. The same definition in other dimensions is used here. -/
public def Space (d : ℕ) := Quotient (equatorRelation d)

public instance quotientTopology (d : ℕ) : TopologicalSpace (Space d) :=
  inferInstanceAs (TopologicalSpace (Quotient (equatorRelation d)))

public def project (d : ℕ) : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Space d) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

public theorem quotient_map (d : ℕ) : IsQuotientMap (project d) := isQuotientMap_quotient_mk'

public theorem project_eq (d : ℕ) (x y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    project d x = project d y ↔ x = y ∨ height d x = 0 ∧ y = -x := Quotient.eq

private lemma same_height (d : ℕ) : FactorsThrough (height d) (project d) := by
  intro x y e; rcases (project_eq ..).mp e with rfl | ⟨h, rfl⟩
  · rfl
  · change x.val (Fin.last d) = -(x.val (Fin.last d)); change x.val (Fin.last d) = 0 at h
    rw [h, neg_zero]

public def quotientHeight (d : ℕ) : C(Space d, ℝ) :=
  (quotient_map d).lift (height d) (same_height d)

@[simp] public theorem quotientHeight_project (d : ℕ) (x) :
    quotientHeight d (project d x) = height d x :=
  DFunLike.congr_fun ((quotient_map d).lift_comp (height d) (same_height d)) x

end EquatorialAntipodes
end
