/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import MathlibExt.Topology.MetricSpace.GeodesicSpace

/-!
# The metric on the orbit space of an isometric action

Let a group `Γ` act by isometries on a pseudometric space `X`. The distance between two orbits,
`dist ⟦x⟧ ⟦y⟧ = Metric.infDist x (MulAction.orbit Γ y) = ⨅ g, dist x (g • y)`, does not depend on
the representatives and defines a pseudometric `MulAction.orbitPseudoMetricSpace` on the orbit space
`MulAction.orbitRel.Quotient Γ X` whose topology is the quotient topology. The quotient map is
`1`-Lipschitz and maps the ball of radius `r` about `x` onto the ball of radius `r` about `⟦x⟧`.

Two orbits are at distance `0` if and only if one lies in the closure of the other, so the
pseudometric is a metric if and only if all orbits are closed. Orbits are closed for properly
discontinuous actions on metric spaces, since properly discontinuous actions on sequential `T₁`
spaces have closed orbits (no local compactness is needed). For actions with closed orbits on
proper spaces the orbit space is proper, hence complete, and it is geodesic if `X` is. Conversely,
if the orbits are discrete and the orbit space is complete, then `X` is complete.

The pseudometric is not an instance: for a subgroup `H` of a commutative (semi)normed group `G`,
the quotient `G ⧸ H` is the orbit space of `H.op`, and it already carries the quotient seminorm.
Use it with `attribute [local instance] MulAction.orbitPseudoMetricSpace` or `letI`.

## Main results

* `MulAction.orbitPseudoMetricSpace`: the orbit pseudometric, with `MulAction.dist_mk` and
  `MulAction.dist_mk_eq_iInf`.
* `MulAction.lipschitzWith_mk`, `MulAction.image_mk_ball`: the quotient map.
* `MulAction.dist_mk_eq_zero_iff`, `MulAction.eq_of_dist_eq_zero_iff_isClosed_orbit`,
  `MulAction.metricSpaceOfIsClosedOrbit`: the pseudometric is a metric if and only if the orbits
  are closed.
* `MulAction.isClosed_orbit_of_properlyDiscontinuousSMul`: orbits of properly discontinuous
  actions on sequential `T₁` spaces are closed; hence `MulAction.metricSpaceOfProperlyDiscontinuous`
  for properly discontinuous isometric actions on metric spaces.
* `MulAction.properSpace_of_isClosed_orbit`, `MulAction.properSpace_of_properlyDiscontinuousSMul`:
  the orbit space of a proper space with closed orbits is proper, hence complete.
* `MulAction.completeSpace_of_discreteTopology_orbit`: if the orbits are discrete and the orbit
  space is complete, then `X` is complete.
* `MulAction.isGeodesicSpace_of_isClosed_orbit`: the orbit space of a proper geodesic space with
  closed orbits is geodesic.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  Springer, §§6.5, 8.1, 8.5 and 13.1.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace Metric.IsGeodesicSegment

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A `1`-Lipschitz map that preserves the distance between the endpoints of a geodesic segment
maps it to a geodesic segment. -/
theorem comp_of_lipschitzWith {γ : ℝ → X} {x y : X} (hγ : IsGeodesicSegment γ x y) {f : X → Y}
    (hf : LipschitzWith 1 f) (hxy : dist (f x) (f y) = dist x y) :
    IsGeodesicSegment (f ∘ γ) (f x) (f y) := by
  obtain ⟨h0, h1, h⟩ := hγ
  have hle : ∀ a b, dist (f a) (f b) ≤ dist a b := fun a b ↦ by
    simpa using hf.dist_le_mul a b
  refine ⟨by simp [h0], by simp [hxy, h1], ?_⟩
  rw [hxy]
  have hord : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), s ≤ t →
      dist ((f ∘ γ) s) ((f ∘ γ) t) = |s - t| := by
    intro s hs t ht hst
    have hD : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, dist_nonneg⟩
    have hE : dist x y ∈ Icc 0 (dist x y) := ⟨dist_nonneg, le_rfl⟩
    have hupper := hle (γ s) (γ t)
    have hfirst := hle (γ 0) (γ s)
    have hlast := hle (γ t) (γ (dist x y))
    have htri := dist_triangle4 (f (γ 0)) (f (γ s)) (f (γ t)) (f (γ (dist x y)))
    rw [h0, h1, hxy] at htri
    rw [h s hs t ht] at hupper
    rw [h 0 hD s hs] at hfirst
    rw [h t ht _ hE] at hlast
    rw [h0] at hfirst
    rw [h1] at hlast
    rw [abs_of_nonpos (by linarith [hs.1] : 0 - s ≤ 0)] at hfirst
    rw [abs_of_nonpos (by linarith [ht.2] : t - dist x y ≤ 0)] at hlast
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at hupper ⊢
    simp only [Function.comp_apply]
    linarith
  intro s hs t ht
  rcases le_total s t with hst | hts
  · exact hord s hs t ht hst
  · rw [dist_comm, abs_sub_comm]
    exact hord t ht s hs hts

end Metric.IsGeodesicSegment

namespace MulAction

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

set_option hygiene false in
/-- The orbit of `x` in the orbit space `MulAction.orbitRel.Quotient Γ X`. -/
local notation "⟦" x "⟧ₒ" => (Quotient.mk (orbitRel Γ X) x : orbitRel.Quotient Γ X)

set_option hygiene false in
/-- The quotient map `X → MulAction.orbitRel.Quotient Γ X`. -/
local notation "πₒ" => (Quotient.mk (orbitRel Γ X) : X → orbitRel.Quotient Γ X)

section PseudoMetric

variable [PseudoMetricSpace X]

/-- The distance from `x` to the orbit of `y` is at most `dist x (g • y)`. -/
@[to_additive]
theorem infDist_orbit_le_dist_smul (x y : X) (g : Γ) : infDist x (orbit Γ y) ≤ dist x (g • y) :=
  infDist_le_dist_of_mem ⟨g, rfl⟩

/-- The distance from `x` to the orbit of `y` is less than `r` if and only if some `g • y` is at
distance less than `r` from `x`. -/
@[to_additive]
theorem infDist_orbit_lt_iff {x y : X} {r : ℝ} :
    infDist x (orbit Γ y) < r ↔ ∃ g : Γ, dist x (g • y) < r := by
  rw [infDist_lt_iff (nonempty_orbit y)]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, h⟩
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨g • y, ⟨g, rfl⟩, h⟩

/-- `r` is at most the distance from `x` to the orbit of `y` if and only if `r ≤ dist x (g • y)`
for all `g`. -/
@[to_additive]
theorem le_infDist_orbit_iff {x y : X} {r : ℝ} :
    r ≤ infDist x (orbit Γ y) ↔ ∀ g : Γ, r ≤ dist x (g • y) := by
  rw [le_infDist (nonempty_orbit y)]
  constructor
  · intro h g
    exact h ⟨g, rfl⟩
  · rintro h _ ⟨g, rfl⟩
    exact h g

variable [IsIsometricSMul Γ X]

/-- For an isometric group action, the distance from `g • x` to an orbit is the distance from
`x`. -/
@[to_additive]
theorem infDist_smul_orbit (g : Γ) (x y : X) :
    infDist (g • x) (orbit Γ y) = infDist x (orbit Γ y) := by
  have himage : (fun z : X ↦ g • z) '' orbit Γ y = orbit Γ y := by
    rw [Set.image_smul, smul_orbit]
  simpa only [himage] using infDist_image (x := x) (t := orbit Γ y) (isometry_smul X g)

/-- For an isometric group action, the distance from `x` to the orbit of `y` equals the distance
from `y` to the orbit of `x`. -/
@[to_additive]
theorem infDist_orbit_comm (x y : X) : infDist x (orbit Γ y) = infDist y (orbit Γ x) := by
  have key : ∀ a b : X, infDist a (orbit Γ b) ≤ infDist b (orbit Γ a) := fun a b ↦
    le_infDist_orbit_iff.2 fun g ↦ by
      calc infDist a (orbit Γ b) ≤ dist a (g⁻¹ • b) := infDist_orbit_le_dist_smul a b g⁻¹
        _ = dist (g • a) b := by rw [← dist_smul g a (g⁻¹ • b), smul_inv_smul]
        _ = dist b (g • a) := dist_comm _ _
  exact le_antisymm (key x y) (key y x)

/-- For a group acting by isometries on a pseudometric space, the distances between orbits satisfy
the triangle inequality. -/
@[to_additive]
theorem infDist_orbit_triangle (x y z : X) :
    infDist x (orbit Γ z) ≤ infDist x (orbit Γ y) + infDist y (orbit Γ z) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg⟩ := infDist_orbit_lt_iff.1 (lt_add_of_pos_right (infDist x (orbit Γ y)) hε)
  have h : infDist x (orbit Γ z) ≤ infDist (g • y) (orbit Γ z) + dist x (g • y) :=
    infDist_le_infDist_add_dist
  rw [infDist_smul_orbit] at h
  linarith

/-- The distance between orbits, as a function on the orbit space. -/
@[to_additive]
def orbitRel.Quotient.infDist : orbitRel.Quotient Γ X → orbitRel.Quotient Γ X → ℝ :=
  Quotient.lift₂ (fun x y : X ↦ Metric.infDist x (MulAction.orbit Γ y)) fun x y x' y' hx hy ↦ by
    obtain ⟨g, rfl⟩ := hx
    obtain ⟨h, rfl⟩ := hy
    simp only [infDist_smul_orbit, orbit_smul]

/-- `orbitRel.Quotient.infDist` on two orbits is the distance from a representative of the first
to the second. -/
@[to_additive]
theorem orbitRel.Quotient.infDist_mk (x y : X) :
    orbitRel.Quotient.infDist ⟦x⟧ₒ ⟦y⟧ₒ =
      Metric.infDist x (MulAction.orbit Γ y) :=
  rfl

/-- For a group acting by isometries on a pseudometric space, the open sets of the orbit space are
the sets that contain, with each orbit, all orbits at distance less than some `ε > 0`. -/
@[to_additive]
theorem orbitRel.Quotient.isOpen_iff_infDist (U : Set (orbitRel.Quotient Γ X)) :
    IsOpen U ↔ ∀ q ∈ U, ∃ ε > 0, ∀ p, orbitRel.Quotient.infDist q p < ε → p ∈ U := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  constructor
  · rintro hU q hq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hq
    refine ⟨ε, hε, fun p hp ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep p
    obtain ⟨g, hg⟩ := infDist_orbit_lt_iff.1 hp
    have hmem : ⟦g • y⟧ₒ ∈ U := hball (by rwa [mem_ball, dist_comm])
    have heq : ⟦g • y⟧ₒ = ⟦y⟧ₒ := Quotient.sound ⟨g, rfl⟩
    rwa [heq] at hmem
  · intro hU
    refine Metric.isOpen_iff.2 fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := hU _ hx
    refine ⟨ε, hε, fun y hy ↦ hball _ ?_⟩
    calc orbitRel.Quotient.infDist ⟦x⟧ₒ ⟦y⟧ₒ
        ≤ dist x ((1 : Γ) • y) := infDist_orbit_le_dist_smul x y 1
      _ < ε := by rwa [one_smul, ← mem_ball', mem_ball]

/-- **The orbit pseudometric.** For an isometric action of a group `Γ` on a pseudometric space
`X`, the pseudometric `dist ⟦x⟧ ⟦y⟧ = infDist x (orbit Γ y)` on the orbit space, whose topology is
the quotient topology. It is not an instance (see the module docstring). -/
@[to_additive /-- **The orbit pseudometric.** For an isometric additive action of `Γ` on a
pseudometric space `X`, the pseudometric `dist ⟦x⟧ ⟦y⟧ = infDist x (orbit Γ y)` on the orbit space,
whose topology is the quotient topology. It is not an instance. -/, instance_reducible]
def orbitPseudoMetricSpace : PseudoMetricSpace (orbitRel.Quotient Γ X) :=
  PseudoMetricSpace.ofDistTopology orbitRel.Quotient.infDist
    (fun q ↦ Quotient.inductionOn q fun x ↦ infDist_zero_of_mem (mem_orbit_self x))
    (fun q p ↦ Quotient.inductionOn₂ q p fun x y ↦ infDist_orbit_comm x y)
    (fun q p s ↦ Quotient.inductionOn₃ q p s fun x y z ↦ infDist_orbit_triangle x y z)
    orbitRel.Quotient.isOpen_iff_infDist

attribute [instance_reducible] AddAction.orbitPseudoMetricSpace

attribute [local instance] orbitPseudoMetricSpace AddAction.orbitPseudoMetricSpace

/-- For the orbit pseudometric of an isometric group action, the distance between two orbits is the
distance from a representative of the first to the second. -/
@[to_additive]
theorem dist_mk (x y : X) :
    dist ⟦x⟧ₒ ⟦y⟧ₒ = infDist x (orbit Γ y) :=
  rfl

/-- For the orbit pseudometric of an isometric group action, the distance between two orbits is
`⨅ g, dist x (g • y)`. -/
@[to_additive]
theorem dist_mk_eq_iInf (x y : X) :
    dist ⟦x⟧ₒ ⟦y⟧ₒ = ⨅ g : Γ, dist x (g • y) := by
  rw [dist_mk]
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun g ↦ infDist_orbit_le_dist_smul x y g
  · rw [infDist_eq_iInf]
    have : Nonempty (orbit Γ y) := (nonempty_orbit y).to_subtype
    refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
    obtain ⟨g, rfl⟩ := hz
    exact ciInf_le ⟨0, by rintro _ ⟨h, rfl⟩; exact dist_nonneg⟩ g

/-- For the orbit pseudometric of an isometric group action, the distance between the orbits of `x`
and `y` is at most `dist x (g • y)`. -/
@[to_additive]
theorem dist_mk_le (x y : X) (g : Γ) :
    dist ⟦x⟧ₒ ⟦y⟧ₒ ≤ dist x (g • y) :=
  infDist_orbit_le_dist_smul x y g

/-- For the orbit pseudometric of an isometric group action, the orbits of `x` and `y` are at
distance less than `r` if and only if some `g • y` is at distance less than `r` from `x`. -/
@[to_additive]
theorem dist_mk_lt_iff {x y : X} {r : ℝ} :
    dist ⟦x⟧ₒ ⟦y⟧ₒ < r ↔ ∃ g : Γ, dist x (g • y) < r :=
  infDist_orbit_lt_iff

/-- For the orbit pseudometric of an isometric group action, the quotient map onto the orbit space
is `1`-Lipschitz. -/
@[to_additive]
theorem lipschitzWith_mk : LipschitzWith 1 πₒ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa using dist_mk_le (Γ := Γ) x y 1

/-- For the orbit pseudometric of an isometric group action, the quotient map sends the ball of
radius `r` about `x` onto the ball of radius `r` about the orbit of `x`. -/
@[to_additive]
theorem image_mk_ball (x : X) (r : ℝ) :
    πₒ '' ball x r = ball ⟦x⟧ₒ r := by
  ext q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  constructor
  · rintro ⟨z, hz, hzy⟩
    rw [← hzy, mem_ball]
    exact (lipschitzWith_mk.dist_le_mul z x).trans_lt (by simpa using hz)
  · intro hq
    rw [mem_ball, dist_comm] at hq
    obtain ⟨g, hg⟩ := (dist_mk_lt_iff (Γ := Γ)).1 hq
    exact ⟨g • y, by rwa [mem_ball, dist_comm], Quotient.sound ⟨g, rfl⟩⟩

/-- For the orbit pseudometric of an isometric group action, the orbits of `x` and `y` are at
distance `0` if and only if `x` lies in the closure of the orbit of `y`. -/
@[to_additive]
theorem dist_mk_eq_zero_iff {x y : X} : dist ⟦x⟧ₒ ⟦y⟧ₒ = 0 ↔ x ∈ closure (orbit Γ y) := by
  rw [dist_mk, mem_closure_iff_infDist_zero (nonempty_orbit y)]

/-- For the orbit pseudometric of an isometric group action, if the orbit of `y` is closed, the
orbits of `x` and `y` are at distance `0` if and only if they are equal. -/
@[to_additive]
theorem dist_mk_eq_zero_iff_of_isClosed {x y : X} (hy : IsClosed (orbit Γ y)) :
    dist ⟦x⟧ₒ ⟦y⟧ₒ = 0 ↔ ⟦x⟧ₒ = ⟦y⟧ₒ := by
  rw [dist_mk_eq_zero_iff, hy.closure_eq, Quotient.eq, orbitRel_apply]

/-- The orbit pseudometric separates points if and only if all orbits are closed. -/
@[to_additive]
theorem eq_of_dist_eq_zero_iff_isClosed_orbit :
    (∀ q p : orbitRel.Quotient Γ X, dist q p = 0 → q = p) ↔ ∀ x : X, IsClosed (orbit Γ x) := by
  refine ⟨fun h y ↦ closure_subset_iff_isClosed.1 fun x hx ↦ ?_, fun h q p ↦
    Quotient.inductionOn₂ q p fun _ y ↦ (dist_mk_eq_zero_iff_of_isClosed (h y)).1⟩
  have := h _ _ (dist_mk_eq_zero_iff.2 hx)
  rwa [Quotient.eq, orbitRel_apply] at this

/-- **The orbit metric.** If all orbits of an isometric action are closed, the orbit pseudometric
is a metric. -/
@[to_additive]
abbrev metricSpaceOfIsClosedOrbit (h : ∀ x : X, IsClosed (orbit Γ x)) :
    MetricSpace (orbitRel.Quotient Γ X) where
  eq_of_dist_eq_zero {q p} := Quotient.inductionOn₂ q p fun _ y ↦
    (dist_mk_eq_zero_iff_of_isClosed (h y)).1

end PseudoMetric

attribute [local instance] orbitPseudoMetricSpace AddAction.orbitPseudoMetricSpace

/-- Orbits of a properly discontinuous action on a sequential `T₁` space are closed. -/
@[to_additive]
theorem isClosed_orbit_of_properlyDiscontinuousSMul [TopologicalSpace X] [T1Space X]
    [SequentialSpace X] [ProperlyDiscontinuousSMul Γ X] (c : X) : IsClosed (orbit Γ c) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u l hu hl
  choose g hg using hu
  replace hg : ∀ n, g n • c = u n := hg
  have hfin : {γ : Γ | ((γ • ·) '' {c} ∩ insert l (range u)).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton
      hl.isCompact_insert_range
  have hrange : (range g).Finite := hfin.subset <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨g n • c, ⟨c, rfl, rfl⟩, by rw [hg n]; exact mem_insert_of_mem _ (mem_range_self n)⟩
  have : Finite (range g) := hrange.to_subtype
  obtain ⟨γ', hγ⟩ := Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨g n, n, rfl⟩ : range g)
  set γ := γ'.1
  have hinf : {n : ℕ | u n = γ • c}.Infinite := by
    refine (Set.infinite_coe_iff.1 hγ).mono fun n hn ↦ ?_
    rw [mem_preimage, mem_singleton_iff] at hn
    rw [mem_ofPred_eq, ← hg n]
    exact congrArg (· • c) (congrArg Subtype.val hn)
  have hfreq : ∃ᶠ n in atTop, u n ∈ ({γ • c} : Set X) :=
    Nat.frequently_atTop_iff_infinite.2 hinf
  rw [isClosed_singleton.mem_of_frequently_of_tendsto hfreq hl]
  exact ⟨γ, rfl⟩

section Proper

variable [PseudoMetricSpace X] [IsIsometricSMul Γ X]

/-- For the orbit pseudometric of an isometric group action, on a proper space with closed orbits,
the closed ball of radius `r` about the orbit of `x` is the image of the closed ball of radius `r`
about `x`. -/
@[to_additive]
theorem image_mk_closedBall [ProperSpace X] (h : ∀ x : X, IsClosed (orbit Γ x)) (x : X)
    (r : ℝ) :
    πₒ '' closedBall x r = closedBall ⟦x⟧ₒ r := by
  ext q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  constructor
  · rintro ⟨z, hz, hzy⟩
    rw [← hzy, mem_closedBall]
    exact (lipschitzWith_mk.dist_le_mul z x).trans (by simpa using hz)
  · intro hq
    rw [mem_closedBall, dist_mk] at hq
    obtain ⟨_, ⟨g, rfl⟩, hmin⟩ := (h x).exists_infDist_eq_dist (nonempty_orbit x) y
    replace hmin : infDist y (orbit Γ x) = dist y (g • x) := hmin
    refine ⟨g⁻¹ • y, ?_, Quotient.sound ⟨g⁻¹, rfl⟩⟩
    rw [mem_closedBall, ← dist_smul g, smul_inv_smul, ← hmin]
    exact hq

/-- The orbit space of a proper space by an isometric action with closed orbits is proper. -/
@[to_additive]
theorem properSpace_of_isClosed_orbit [ProperSpace X] (h : ∀ x : X, IsClosed (orbit Γ x)) :
    ProperSpace (orbitRel.Quotient Γ X) where
  isCompact_closedBall q r := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [← image_mk_closedBall h]
    exact (isCompact_closedBall x r).image continuous_quotient_mk'

/-- **The orbit space of a geodesic space is geodesic.** If `X` is a proper geodesic space and the
orbits of an isometric action are closed, the orbit space is a geodesic space: a geodesic segment
from `x` to a closest point `g • y` of the orbit of `y` maps to a geodesic segment from the orbit of
`x` to the orbit of `y`. -/
@[to_additive]
theorem isGeodesicSpace_of_isClosed_orbit [ProperSpace X] (h : ∀ x : X, IsClosed (orbit Γ x))
    (hX : IsGeodesicSpace X) : IsGeodesicSpace (orbitRel.Quotient Γ X) := by
  intro q p
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep p
  obtain ⟨_, ⟨g, rfl⟩, hmin⟩ := (h y).exists_infDist_eq_dist (nonempty_orbit y) x
  obtain ⟨γ, hγ⟩ := hX x (g • y)
  have hgy : ⟦g • y⟧ₒ = ⟦y⟧ₒ :=
    Quotient.sound ⟨g, rfl⟩
  refine ⟨πₒ ∘ γ, ?_⟩
  have hseg := hγ.comp_of_lipschitzWith lipschitzWith_mk (by rw [hgy, dist_mk, hmin])
  rwa [hgy] at hseg

end Proper

section Metric

variable [MetricSpace X] [IsIsometricSMul Γ X] [ProperlyDiscontinuousSMul Γ X]

/-- The orbit metric of a properly discontinuous isometric action on a metric space. -/
@[to_additive]
abbrev metricSpaceOfProperlyDiscontinuous : MetricSpace (orbitRel.Quotient Γ X) :=
  metricSpaceOfIsClosedOrbit isClosed_orbit_of_properlyDiscontinuousSMul

/-- The orbit space of a proper metric space by a properly discontinuous isometric action is
proper, hence complete. -/
@[to_additive]
theorem properSpace_of_properlyDiscontinuousSMul [ProperSpace X] :
    ProperSpace (orbitRel.Quotient Γ X) :=
  properSpace_of_isClosed_orbit isClosed_orbit_of_properlyDiscontinuousSMul

end Metric

section Complete

variable [PseudoMetricSpace X] [IsIsometricSMul Γ X]

omit [IsIsometricSMul Γ X] in
/-- If the orbit of `x` is discrete, there is `r > 0` such that `g • x` is at distance at least
`r` from `x` whenever `g • x ≠ x`. -/
@[to_additive]
private theorem exists_pos_le_dist_smul_of_discreteTopology (x : X)
    (h : DiscreteTopology (orbit Γ x)) :
    ∃ r > 0, ∀ g : Γ, g • x ≠ x → r ≤ dist x (g • x) := by
  have hopen : IsOpen ({⟨x, mem_orbit_self x⟩} : Set (orbit Γ x)) := isOpen_discrete _
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 hopen
  have hx : x ∈ U := by
    have : (⟨x, mem_orbit_self x⟩ : orbit Γ x) ∈ (Subtype.val ⁻¹' U) := by
      rw [hpre]; exact mem_singleton _
    exact this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨r, hr, fun g hg ↦ not_lt.1 fun hlt ↦ hg ?_⟩
  have hmem : (⟨g • x, g, rfl⟩ : orbit Γ x) ∈ (Subtype.val ⁻¹' U) :=
    hball (by rwa [mem_ball, dist_comm])
  rw [hpre] at hmem
  exact congrArg Subtype.val (mem_singleton_iff.1 hmem)

/-- **Completeness lifts from the orbit space.** If the orbits of an isometric action are discrete
and the orbit space is complete, then `X` is complete. -/
@[to_additive]
theorem completeSpace_of_discreteTopology_orbit (h : ∀ x : X, DiscreteTopology (orbit Γ x))
    [CompleteSpace (orbitRel.Quotient Γ X)] : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hq : CauchySeq (πₒ ∘ u) :=
    lipschitzWith_mk.uniformContinuous.comp_cauchySeq hu
  obtain ⟨q, hlim⟩ := cauchySeq_tendsto_of_complete hq
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨r, hr, hsep⟩ := exists_pos_le_dist_smul_of_discreteTopology x (h x)
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu (r / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim (r / 4) (by positivity)
  set N := max N₁ N₂
  obtain ⟨g₀, hg₀⟩ := (dist_mk_lt_iff (Γ := Γ)).1 (hN₂ N (le_max_right _ _))
  refine ⟨g₀ • x, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hlim (min ε (r / 4)) (lt_min hε (by positivity))
  refine ⟨max N N₃, fun n hn ↦ ?_⟩
  obtain ⟨g, hg⟩ := (dist_mk_lt_iff (Γ := Γ)).1 (hN₃ n ((le_max_right _ _).trans hn))
  have hsame : g • x = g₀ • x := by
    by_contra hne
    have hne' : (g₀⁻¹ * g) • x ≠ x := fun hfix ↦ hne <| by
      simpa [mul_smul] using congrArg (g₀ • ·) hfix
    have hlow := hsep _ hne'
    have htrans : dist (g₀ • x) (g • x) = dist x ((g₀⁻¹ * g) • x) := by
      rw [← dist_smul g₀⁻¹, inv_smul_smul, mul_smul]
    rw [← htrans] at hlow
    have hNn : dist (u N) (u n) < r / 4 :=
      hN₁ N (le_max_left _ _) n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hgn : dist (u n) (g • x) < r / 4 := hg.trans_le (min_le_right _ _)
    have := dist_triangle4 (g₀ • x) (u N) (u n) (g • x)
    rw [dist_comm (g₀ • x) (u N)] at this
    linarith
  rw [← hsame]
  exact hg.trans_le (min_le_left _ _)

end Complete

end MulAction
