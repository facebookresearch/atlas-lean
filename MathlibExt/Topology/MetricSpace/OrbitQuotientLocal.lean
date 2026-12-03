/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OrbitQuotient

/-!
# The orbit space near an orbit

Let a group `Γ` act by isometries on a pseudometric space `X`, and let `x : X`. The stabilizer
`MulAction.stabilizer Γ x` acts isometrically on the ball `Metric.ball x r`. Suppose that every
point `g • x ≠ x` of the orbit of `x` is at distance at least `2 r` from `x`. Then two points of
the ball lie in the same `Γ`-orbit only if they lie in the same orbit of the stabilizer, and the
orbit space of the stabilizer acting on the ball is homeomorphic, through the quotient map, to the
ball of radius `r` about the orbit of `x` in the orbit space of `X` (with the orbit pseudometric
`MulAction.orbitPseudoMetricSpace`). If the points `g • x ≠ x` are at distance at least `4 r`, this
homeomorphism is an isometry.

For a properly discontinuous action on a metric space, the points `g • x ≠ x` stay at a positive
distance from `x` (no local compactness is needed), so such radii `r > 0` exist; the stabilizer is
then finite (`ProperlyDiscontinuousSMul.finite_stabilizer`).

## Main results

* `MulAction.mem_stabilizer_of_smul_eq`: elements of `Γ` sending a point of the ball to a point of
  the ball fix `x`.
* `MulAction.ballOrbitHomeomorph`: the homeomorphism
  `orbitRel.Quotient (stabilizer Γ x) (ball x r) ≃ₜ ball ⟦x⟧ r`.
* `MulAction.ballOrbitIsometryEquiv`: the isometry, under the stronger bound.
* `MulAction.exists_pos_le_dist_smul_of_properlyDiscontinuousSMul`,
  `MulAction.exists_ballOrbitIsometryEquiv`: for properly discontinuous actions on metric spaces.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §13.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [PseudoMetricSpace X] [IsIsometricSMul Γ X]

attribute [local instance] orbitPseudoMetricSpace AddAction.orbitPseudoMetricSpace

set_option hygiene false in
/-- The orbit of `x` in the orbit space `MulAction.orbitRel.Quotient Γ X`. -/
local notation "⟦" x "⟧ₒ" => (Quotient.mk (orbitRel Γ X) x : orbitRel.Quotient Γ X)

/-- The stabilizer of `x` acts on the ball `Metric.ball x r`. -/
@[to_additive]
instance instMulActionStabilizerBall (x : X) (r : ℝ) :
    MulAction (stabilizer Γ x) (ball x r) where
  smul g y := ⟨(g : Γ) • (y : X), by
    change dist ((g : Γ) • (y : X)) x < r
    simpa only [mem_stabilizer_iff.1 g.2] using (dist_smul (g : Γ) (y : X) x).trans_lt y.2⟩
  one_smul y := Subtype.ext (one_smul Γ (y : X))
  mul_smul g h y := Subtype.ext (mul_smul (g : Γ) (h : Γ) (y : X))

@[to_additive (attr := simp)]
theorem coe_stabilizer_smul_ball {x : X} {r : ℝ} (g : stabilizer Γ x) (y : ball x r) :
    ((g • y : ball x r) : X) = (g : Γ) • (y : X) :=
  rfl

/-- The stabilizer of `x` acts isometrically on the ball `Metric.ball x r`. -/
@[to_additive]
instance instIsIsometricSMulStabilizerBall (x : X) (r : ℝ) :
    IsIsometricSMul (stabilizer Γ x) (ball x r) where
  isometry_smul g y z := edist_smul_left (g : Γ) (y : X) (z : X)

/-- If every point `g • x ≠ x` is at distance at least `2 r` from `x`, an element of `Γ` sending a
point of `ball x r` to a point of `ball x r` fixes `x`. -/
@[to_additive]
theorem mem_stabilizer_of_smul_eq {x y z : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x)) (hy : y ∈ ball x r)
    (hz : z ∈ ball x r) {g : Γ} (hg : g • z = y) : g ∈ stabilizer Γ x := by
  rw [mem_stabilizer_iff]
  by_contra hne
  have h₁ := hgap g hne
  have h₂ := dist_triangle x y (g • x)
  have h₃ : dist y (g • x) = dist z x := by rw [← hg, dist_smul]
  rw [mem_ball] at hy hz
  rw [dist_comm] at hy
  linarith

/-- If every point `g • x ≠ x` is at distance at least `4 r` from `x`, then for `y, z` in
`ball x r` and `g • x ≠ x`, the point `g • z` is farther from `y` than `z` is. -/
@[to_additive]
theorem dist_lt_dist_smul {x y z : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x)) (hy : y ∈ ball x r)
    (hz : z ∈ ball x r) {g : Γ} (hg : g • x ≠ x) : dist y z < dist y (g • z) := by
  have h₁ := hgap g hg
  have h₂ := dist_triangle4 x y (g • z) (g • x)
  have h₃ := dist_triangle y x z
  rw [dist_smul] at h₂
  rw [mem_ball] at hy hz
  rw [dist_comm] at hy
  rw [dist_comm y x, dist_comm x z] at h₃
  linarith

/-- The map from `ball x r` to the ball of radius `r` about the orbit of `x` in the orbit space, for
the orbit pseudometric `MulAction.orbitPseudoMetricSpace`. -/
@[to_additive /-- The map from `ball x r` to the ball of radius `r` about the orbit of `x` in the
orbit space, for the orbit pseudometric `AddAction.orbitPseudoMetricSpace`. -/]
def ballToOrbitBall (x : X) (r : ℝ) (y : ball x r) : ball ⟦x⟧ₒ r :=
  ⟨⟦(y : X)⟧ₒ, by
    rw [mem_ball]
    exact (dist_mk_le (Γ := Γ) (y : X) x 1).trans_lt (by rw [one_smul]; exact y.2)⟩

@[to_additive]
theorem ballToOrbitBall_smul (x : X) (r : ℝ) (g : stabilizer Γ x) (y : ball x r) :
    ballToOrbitBall (Γ := Γ) x r (g • y) = ballToOrbitBall x r y :=
  Subtype.ext (Quotient.sound ⟨(g : Γ), rfl⟩)

/-- The map from the orbit space of the stabilizer of `x` acting on `ball x r` to the ball of
radius `r` about the orbit of `x` (for the orbit pseudometric `MulAction.orbitPseudoMetricSpace`),
induced by the quotient map. -/
@[to_additive /-- The map from the orbit space of the stabilizer of `x` acting on `ball x r` to
the ball of radius `r` about the orbit of `x` (for the orbit pseudometric
`AddAction.orbitPseudoMetricSpace`), induced by the quotient map. -/]
def ballOrbitMap (x : X) (r : ℝ) :
    orbitRel.Quotient (stabilizer Γ x) (ball x r) → ball ⟦x⟧ₒ r :=
  Quotient.lift (ballToOrbitBall (Γ := Γ) x r) fun _ _ ⟨g, hg⟩ ↦ by
    rw [← hg, ballToOrbitBall_smul]

@[to_additive (attr := simp)]
theorem ballOrbitMap_mk (x : X) (r : ℝ) (y : ball x r) :
    ballOrbitMap (Γ := Γ) x r (Quotient.mk _ y) = ballToOrbitBall x r y :=
  rfl

@[to_additive]
theorem ballOrbitMap_surjective (x : X) (r : ℝ) :
    Function.Surjective (ballOrbitMap (Γ := Γ) x r) := by
  rintro ⟨q, hq⟩
  rw [← image_mk_ball] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  exact ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩

@[to_additive]
theorem ballOrbitMap_injective {x : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x)) :
    Function.Injective (ballOrbitMap (Γ := Γ) x r) := by
  intro q p hqp
  induction q using Quotient.inductionOn with | h y => ?_
  induction p using Quotient.inductionOn with | h z => ?_
  have h : ⟦(y : X)⟧ₒ = ⟦(z : X)⟧ₒ := congrArg Subtype.val hqp
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact Quotient.sound ⟨⟨g, mem_stabilizer_of_smul_eq hgap y.2 z.2 hg⟩, Subtype.ext hg⟩

/-- The orbits of `y` and `z` in the orbit space of `X` are at the same distance as their orbits
under the stabilizer of `x` in `ball x r`, if every point `g • x ≠ x` is at distance at least `4 r`
from `x`. -/
@[to_additive]
theorem dist_ballOrbitMap {x : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x))
    (q p : orbitRel.Quotient (stabilizer Γ x) (ball x r)) :
    dist (ballOrbitMap x r q) (ballOrbitMap x r p) = dist q p := by
  induction q using Quotient.inductionOn with | h y => ?_
  induction p using Quotient.inductionOn with | h z => ?_
  rw [ballOrbitMap_mk, ballOrbitMap_mk, Subtype.dist_eq]
  change dist ⟦(y : X)⟧ₒ ⟦(z : X)⟧ₒ =
    dist (Quotient.mk (orbitRel (stabilizer Γ x) (ball x r)) y :
      orbitRel.Quotient (stabilizer Γ x) (ball x r)) (Quotient.mk _ z)
  rw [dist_mk, dist_mk]
  refine le_antisymm ?_ ?_
  · refine le_infDist_orbit_iff.2 fun g ↦ ?_
    rw [Subtype.dist_eq, coe_stabilizer_smul_ball]
    exact infDist_orbit_le_dist_smul _ _ _
  · refine le_infDist_orbit_iff.2 fun g ↦ ?_
    by_cases hg : g • x = x
    · calc infDist y (orbit (stabilizer Γ x) z) ≤ dist y (⟨g, hg⟩ • z) :=
            infDist_orbit_le_dist_smul _ _ _
        _ = dist (y : X) (g • (z : X)) := by rw [Subtype.dist_eq, coe_stabilizer_smul_ball]
    · calc infDist y (orbit (stabilizer Γ x) z) ≤ dist y ((1 : stabilizer Γ x) • z) :=
            infDist_orbit_le_dist_smul _ _ _
        _ = dist (y : X) (z : X) := by rw [one_smul, Subtype.dist_eq]
        _ ≤ dist (y : X) (g • (z : X)) := (dist_lt_dist_smul hgap y.2 z.2 hg).le

@[to_additive]
theorem continuous_ballOrbitMap (x : X) (r : ℝ) : Continuous (ballOrbitMap (Γ := Γ) x r) :=
  continuous_quot_lift _ <|
    ((lipschitzWith_mk (Γ := Γ)).continuous.comp continuous_subtype_val).subtype_mk _

@[to_additive]
theorem isOpenMap_ballOrbitMap (x : X) (r : ℝ) : IsOpenMap (ballOrbitMap (Γ := Γ) x r) := by
  intro U hU
  set V : Set (ball x r) := Quotient.mk _ ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_quotient_mk'
  have himage : ballOrbitMap x r '' U = Subtype.val ⁻¹'
      ((Quotient.mk (orbitRel Γ X) : X → orbitRel.Quotient Γ X) '' (Subtype.val '' V)) := by
    ext ⟨q, hq⟩
    constructor
    · rintro ⟨p, hp, hpq⟩
      induction p using Quotient.inductionOn with | h y => ?_
      exact ⟨y, ⟨y, hp, rfl⟩, congrArg Subtype.val hpq⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hyq⟩
      exact ⟨Quotient.mk _ y, hy, Subtype.ext hyq⟩
  rw [himage]
  exact (isOpenMap_quotient_mk'_mul _ (isOpen_ball.isOpenMap_subtype_val V hV)).preimage
    continuous_subtype_val

/-- **The orbit space near an orbit.** If every point `g • x ≠ x` is at distance at least `2 r`
from `x`, the orbit space of the stabilizer of `x` acting on `ball x r` is homeomorphic, through the
quotient map, to the ball of radius `r` about the orbit of `x` in the orbit space of `X`, for the
orbit pseudometric `MulAction.orbitPseudoMetricSpace`. -/
@[to_additive /-- **The orbit space near an orbit.** If every point `g +ᵥ x ≠ x` is at distance at
least `2 r` from `x`, the orbit space of the stabilizer of `x` acting on `ball x r` is
homeomorphic, through the quotient map, to the ball of radius `r` about the orbit of `x` in the
orbit space of `X`, for the orbit pseudometric `AddAction.orbitPseudoMetricSpace`. -/]
def ballOrbitHomeomorph {x : X} {r : ℝ} (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x)) :
    orbitRel.Quotient (stabilizer Γ x) (ball x r) ≃ₜ ball ⟦x⟧ₒ r :=
  (Equiv.ofBijective _ ⟨ballOrbitMap_injective hgap, ballOrbitMap_surjective x r⟩
    ).toHomeomorphOfContinuousOpen (continuous_ballOrbitMap x r) (isOpenMap_ballOrbitMap x r)

@[to_additive (attr := simp)]
theorem ballOrbitHomeomorph_mk {x : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x)) (y : ball x r) :
    (ballOrbitHomeomorph hgap (Quotient.mk _ y) : orbitRel.Quotient Γ X) = ⟦(y : X)⟧ₒ :=
  rfl

omit [IsIsometricSMul Γ X] in
/-- If every point `g • x ≠ x` is at distance at least `4 r` from `x`, it is at distance at least
`2 r` from `x`. -/
@[to_additive two_mul_le_dist_vadd_of_four_mul_le /-- If every point `g +ᵥ x ≠ x` is at distance
at least `4 r` from `x`, it is at distance at least `2 r` from `x`. -/]
theorem two_mul_le_dist_smul_of_four_mul_le {x : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x)) :
    ∀ g : Γ, g • x ≠ x → 2 * r ≤ dist x (g • x) := fun g hg ↦ by
  have h := hgap g hg
  by_cases hr : 0 ≤ r
  · linarith
  · linarith [dist_nonneg (x := x) (y := g • x)]

/-- **The orbit space near an orbit, metrically.** If every point `g • x ≠ x` is at distance at
least `4 r` from `x`, the orbit space of the stabilizer of `x` acting on `ball x r` is isometric,
through the quotient map, to the ball of radius `r` about the orbit of `x` in the orbit space of
`X`, for the orbit pseudometric `MulAction.orbitPseudoMetricSpace`. -/
@[to_additive /-- **The orbit space near an orbit, metrically.** If every point `g +ᵥ x ≠ x` is at
distance at least `4 r` from `x`, the orbit space of the stabilizer of `x` acting on `ball x r` is
isometric, through the quotient map, to the ball of radius `r` about the orbit of `x` in the orbit
space of `X`, for the orbit pseudometric `AddAction.orbitPseudoMetricSpace`. -/]
def ballOrbitIsometryEquiv {x : X} {r : ℝ} (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x)) :
    orbitRel.Quotient (stabilizer Γ x) (ball x r) ≃ᵢ ball ⟦x⟧ₒ r where
  toEquiv := (ballOrbitHomeomorph (two_mul_le_dist_smul_of_four_mul_le hgap)).toEquiv
  isometry_toFun := Isometry.of_dist_eq (dist_ballOrbitMap hgap)

@[to_additive (attr := simp)]
theorem ballOrbitIsometryEquiv_mk {x : X} {r : ℝ}
    (hgap : ∀ g : Γ, g • x ≠ x → 4 * r ≤ dist x (g • x)) (y : ball x r) :
    (ballOrbitIsometryEquiv hgap (Quotient.mk _ y) : orbitRel.Quotient Γ X) = ⟦(y : X)⟧ₒ :=
  rfl

/-- For a properly discontinuous action on a metric space, the points `g • x ≠ x` of an orbit stay
at a positive distance from `x`. -/
@[to_additive]
theorem exists_pos_le_dist_smul_of_properlyDiscontinuousSMul {Y : Type*} [MetricSpace Y]
    [MulAction Γ Y] [ProperlyDiscontinuousSMul Γ Y] (x : Y) :
    ∃ s > 0, ∀ g : Γ, g • x ≠ x → s ≤ dist x (g • x) := by
  by_contra! h
  choose g hg hlt using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n ↦ g n • x) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hlt n).le
  have hfin : {γ : Γ | ((γ • ·) '' {x} ∩ insert x (range fun n ↦ g n • x)).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
      hlim.isCompact_insert_range
  have hrange : (range g).Finite := hfin.subset <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨g n • x, ⟨x, rfl, rfl⟩, mem_insert_of_mem _ (mem_range_self n)⟩
  have : Finite (range g) := hrange.to_subtype
  obtain ⟨γ', hγ⟩ := Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨g n, n, rfl⟩ : range g)
  obtain ⟨n₀, hn₀⟩ := γ'.2
  have hinf : {n : ℕ | g n • x = γ'.1 • x}.Infinite := by
    refine (Set.infinite_coe_iff.1 hγ).mono fun n hn ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hn
    exact congrArg (· • x) (congrArg Subtype.val hn)
  have hfreq : ∃ᶠ n in atTop, g n • x ∈ ({γ'.1 • x} : Set Y) :=
    Nat.frequently_atTop_iff_infinite.2 hinf
  have hfix := isClosed_singleton.mem_of_frequently_of_tendsto hfreq hlim
  rw [mem_singleton_iff, ← hn₀] at hfix
  exact hg n₀ hfix.symm

/-- For a properly discontinuous isometric action on a metric space, every point `x` has a ball of
positive radius `r` whose orbit space under the stabilizer of `x` is isometric, through the
quotient map, to the ball of radius `r` about the orbit of `x` in the orbit space. -/
@[to_additive]
theorem exists_ballOrbitIsometryEquiv {Y : Type*} [MetricSpace Y] [MulAction Γ Y]
    [IsIsometricSMul Γ Y] [ProperlyDiscontinuousSMul Γ Y] (x : Y) :
    ∃ r > 0, ∃ e : orbitRel.Quotient (stabilizer Γ x) (ball x r) ≃ᵢ
        ball (Quotient.mk (orbitRel Γ Y) x : orbitRel.Quotient Γ Y) r,
      ∀ y : ball x r, (e (Quotient.mk _ y) : orbitRel.Quotient Γ Y) = Quotient.mk _ (y : Y) := by
  obtain ⟨s, hs, hgap⟩ := exists_pos_le_dist_smul_of_properlyDiscontinuousSMul (Γ := Γ) x
  have hgap' : ∀ g : Γ, g • x ≠ x → 4 * (s / 4) ≤ dist x (g • x) := fun g hg ↦ by
    linarith [hgap g hg]
  exact ⟨s / 4, by positivity, ballOrbitIsometryEquiv hgap', fun _ ↦ rfl⟩

end MulAction
