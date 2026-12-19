/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Models
public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Polar
public import MathlibExt.Topology.Sphere.SuspensionQuotient
import Mathlib.Tactic

/-!
# Compactifying the open annulus by identifying the two poles of a round sphere
-/

public noncomputable section
open AlgebraicTopology Metric Topology OnePoint
open scoped unitInterval
namespace PinchedSuspension
local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

local instance circle_nonempty :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (1+1))) 1) := ⟨northPt 1⟩

private lemma sphere_ends : ends (sphereSuspensionQuotientMap 1) := by
  rintro ⟨x,t⟩ ⟨y,u⟩; constructor
  · intro h; obtain ⟨e, h0 | h1 | hxy⟩ := sphereSuspensionQuotientMap_eq 1 _ _ h
    exacts [.inr ⟨e,.inl h0⟩, .inr ⟨e,.inr h1⟩, .inl (Prod.ext hxy e)]
  · rintro (e | ⟨h,h0 | h1⟩)
    · exact congrArg _ e
    · change t = u at h; change t = 0 at h0; subst u; subst t; simp
    · change t = u at h; change t = 1 at h1; subst u; subst t; simp

-- Parametrize the target setoid, so clients with the same public pole quotient need no new carrier.
variable (s : Setoid S) (hs : ∀ x y, s x y ↔ x = y ∨
  (x = southPt 2 ∨ x = northPt 2) ∧ (y = southPt 2 ∨ y = northPt 2))

include hs in
private lemma sphere_kernel (z w : E × I) :
    s (sphereSuspensionQuotientMap 1 z) (sphereSuspensionQuotientMap 1 w) ↔ z = w ∨
    (z.2 = 0 ∨ z.2 = 1) ∧ (w.2 = 0 ∨ w.2 = 1) := by
  rw [hs, ← identify_iff]
  exact merged_kernel _ _ _ sphere_ends (sphereSuspensionQuotientMap_zero 1)
    (sphereSuspensionQuotientMap_one 1) z w

/-- **The open planar annulus compactifies to the sphere with its two poles identified.**
The one-point compactification of $\{(x,y):1<x^2+y^2<2\}$ is homeomorphic to the quotient of
the round two-sphere by the relation identifying the north and south poles and no other points.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1), printed p. 102. -/
def annulusHomeomorph : Quotient s ≃ₜ OnePoint annulus :=
  (coordinates (K := E) (sphereSuspensionQuotientMap 1)
    (sphereSuspensionQuotientMap_isQuotientMap 1) s (sphere_kernel s hs)).trans
      polar.symm.onePointCongr

lemma annulus_finite (z : annulus) :
    annulusHomeomorph s hs ⟦sphereSuspensionQuotientMap 1 ((polar z).1, time (polar z).2)⟧ =
      ↑z := by
  unfold annulusHomeomorph; rw [Homeomorph.trans_apply, coordinates_mk, cap_finite]
  exact congrArg OnePoint.some (polar.symm_apply_apply z)

lemma annulus_infty : annulusHomeomorph s hs ⟦southPt 2⟧ = ∞ ∧
    annulusHomeomorph s hs ⟦northPt 2⟧ = ∞ := by
  let x : E := northPt 1
  constructor
  · rw [← sphereSuspensionQuotientMap_zero 1 x]; unfold annulusHomeomorph
    rw [Homeomorph.trans_apply, coordinates_mk, cap_end _ (Or.inl rfl)]; rfl
  · rw [← sphereSuspensionQuotientMap_one 1 x]; unfold annulusHomeomorph
    rw [Homeomorph.trans_apply, coordinates_mk, cap_end _ (Or.inr rfl)]; rfl

end PinchedSuspension
