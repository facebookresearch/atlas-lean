/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

/-!
# Billiard tables and billiard flows

A billiard table is an open, connected and bounded set in the plane whose boundary has an inward
unit normal at all but finitely many points. A regular path moves at unit speed along straight
lines inside the table and reflects at the boundary, and a billiard flow is a family of partial
maps of the phase space that follows the regular paths. This module states these notions and
proves that every billiard table carries a billiard flow
(`WantedExt.Dynamics.BilliardTablesAndFlows.billiard_flow`).

## Implementation notes

* The module keeps the names, the statements and the namespace it had in `WantedExt`.
* The flow sends a phase point to the end point of a regular path through it. A regular path is
  determined by its position and velocity at one time: the inward unit normal at a boundary point
  is unique, so each collision has one outcome, and the set of times at which two regular paths
  agree is open and closed in their common time interval.
* Gluing two regular paths that agree at a common time gives the composition law, and a time
  shift gives the reversal law.
* The proof uses only that the table is open.

## References

* E. Miranda and I. Ramos, *Two-dimensional billiards are Turing complete*, Proc. Natl. Acad. Sci.
  USA 123 (2026), no. 37, e2614500123, https://doi.org/10.1073/pnas.2614500123 (not read); read in
  arXiv:2512.19156v5, Section 2.1, pp. 3–4.
-/

@[expose] public section

namespace WantedExt.Dynamics.BilliardTablesAndFlows

open Set
open scoped ContDiff

-- `Plane` keeps the form it had in `WantedExt`, with no docstring.
@[nolint docBlame]
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `n` is the inward unit normal of `B` at `q` when `q ∈ ∂B`, `‖n‖ = 1`, and on an open
neighbourhood `U` of `q` some `C^∞` function `f` has `f q = 0`, `x ∈ B ↔ 0 < f x` for `x ∈ U`,
and `Df(q) w = c ⟨n, w⟩` for every `w`, for some `c > 0`. -/
def IsInwardUnitNormal (B : Set Plane) (q n : Plane) : Prop :=
  q ∈ frontier B ∧ ‖n‖ = 1 ∧
    ∃ U : Set Plane, IsOpen U ∧ q ∈ U ∧
      ∃ f : Plane → ℝ, ContDiffOn ℝ ∞ f U ∧ f q = 0 ∧
        (∀ x ∈ U, x ∈ B ↔ 0 < f x) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ w : Plane, fderiv ℝ f q w = c * inner ℝ n w

/-- The boundary points of `B` at which `B` has no inward unit normal. -/
def singularPoints (B : Set Plane) : Set Plane :=
  {q ∈ frontier B | ¬ ∃ n : Plane, IsInwardUnitNormal B q n}

/-- `B` is a billiard table when it is open, connected (so nonempty) and bounded, and its set
`singularPoints B` of boundary points with no inward unit normal is finite. -/
def IsBilliardTable (B : Set Plane) : Prop :=
  IsOpen B ∧ IsConnected B ∧ Bornology.IsBounded B ∧ (singularPoints B).Finite

/-- Pairs `(q, v)` of an interior position `q ∈ B` and a Euclidean unit velocity `‖v‖ = 1`. -/
abbrev PhaseSpace (B : Set Plane) := {z : Plane × Plane // z.1 ∈ B ∧ ‖z.2‖ = 1}

/-- A regular path in `B`: an open interval `I` of times, a position `q`, continuous on `I`,
and a velocity `v` with `q t ∈ closure B`, `‖v t‖ = 1` and `q t ∉ singularPoints B` for
`t ∈ I`, such that:

- for `a < b` in `I` with `q t ∈ B` on `(a, b)`: `q b = q a + (b - a) v a`, and
  `q t = q a + (t - a) v a` and `v t = v a` for `t ∈ [a, b)`;
- at each `t ∈ I` with `q t ∈ ∂B` there are `δ > 0`, unit vectors `v⁻` and `v⁺`, and an inward
  unit normal `n` at `q t` with `v⁺ = v⁻ - 2 ⟨v⁻, n⟩ n`, `∠(-v⁻, n) = ∠(v⁺, n)` and `v t = v⁺`;
  on `I ∩ (t - δ, t)` the motion is `q s = q t + (s - t) v⁻` inside `B` with velocity `v⁻`, and on
  `I ∩ (t, t + δ)` it is `q s = q t + (s - t) v⁺` inside `B` with velocity `v⁺`. -/
structure RegularPath (B : Set Plane) where
  timeDomain : Set ℝ
  open_timeDomain : IsOpen timeDomain
  interval_timeDomain : OrdConnected timeDomain
  position : ℝ → Plane
  velocity : ℝ → Plane
  continuous_position : ContinuousOn position timeDomain
  position_mem : ∀ t ∈ timeDomain, position t ∈ closure B
  unit_speed : ∀ t ∈ timeDomain, ‖velocity t‖ = 1
  avoids_singularities : ∀ t ∈ timeDomain, position t ∉ singularPoints B
  free_flight : ∀ a ∈ timeDomain, ∀ b ∈ timeDomain, a < b →
    (∀ t ∈ Ioo a b, position t ∈ B) →
    position b = position a + (b - a) • velocity a ∧
      ∀ t ∈ Ico a b,
        position t = position a + (t - a) • velocity a ∧ velocity t = velocity a
  collision : ∀ t ∈ timeDomain, position t ∈ frontier B →
    ∃ δ : ℝ, 0 < δ ∧ ∃ incoming outgoing n : Plane,
      ‖incoming‖ = 1 ∧ ‖outgoing‖ = 1 ∧ IsInwardUnitNormal B (position t) n ∧
      outgoing = incoming - (2 * inner ℝ incoming n) • n ∧
      InnerProductGeometry.angle (-incoming) n = InnerProductGeometry.angle outgoing n ∧
      velocity t = outgoing ∧
      (∀ s ∈ timeDomain ∩ Ioo (t - δ) t,
        position s ∈ B ∧ position s = position t + (s - t) • incoming ∧
          velocity s = incoming) ∧
      (∀ s ∈ timeDomain ∩ Ioo t (t + δ),
        position s ∈ B ∧ position s = position t + (s - t) • outgoing ∧
          velocity s = outgoing)

/-- `Evolves B t z z'`: some regular path `γ` has `0` and `t` in its time interval, position
and velocity `z` at time `0`, and position and velocity `z'` at time `t`. -/
def Evolves (B : Set Plane) (t : ℝ) (z z' : PhaseSpace B) : Prop :=
  ∃ γ : RegularPath B, 0 ∈ γ.timeDomain ∧ t ∈ γ.timeDomain ∧
    γ.position 0 = z.val.1 ∧ γ.velocity 0 = z.val.2 ∧
    γ.position t = z'.val.1 ∧ γ.velocity t = z'.val.2

/-- A billiard flow on `B`: partial maps `φ_t` (`evolve t`) of the phase space with
`z' ∈ φ_t z ↔ Evolves B t z z'`, `z ∈ φ_0 z`, `z' ∈ φ_s z → z'' ∈ φ_t z' → z'' ∈ φ_{s+t} z`,
and `z' ∈ φ_t z → z ∈ φ_{-t} z'`. -/
structure BilliardFlow (B : Set Plane) where
  evolve : ℝ → PhaseSpace B → Part (PhaseSpace B)
  graph : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z ↔ Evolves B t z z'
  zero : ∀ z : PhaseSpace B, z ∈ evolve 0 z
  compose : ∀ (s t : ℝ) (z z' z'' : PhaseSpace B),
    z' ∈ evolve s z → z'' ∈ evolve t z' → z'' ∈ evolve (s + t) z
  reverse : ∀ (t : ℝ) (z z' : PhaseSpace B), z' ∈ evolve t z → z ∈ evolve (-t) z'

-- These structure fields keep the form they had in `WantedExt`, with no docstrings.
attribute [nolint docBlame] RegularPath.timeDomain RegularPath.position RegularPath.velocity
  BilliardFlow.evolve

/-- Periodicity requires a positive return time and equality of both phase coordinates. -/
def IsPeriodic (B : Set Plane) (φ : BilliardFlow B) (z : PhaseSpace B) : Prop :=
  ∃ T : ℝ, 0 < T ∧ z ∈ φ.evolve T z

/-- Rational coordinates encoded by signed numerators and positive natural denominators. -/
noncomputable def rationalApproximation (a : (ℤ × ℕ) × (ℤ × ℕ)) : Plane :=
  WithLp.toLp 2 ![(a.1.1 : ℝ) / (a.1.2 + 1 : ℕ), (a.2.1 : ℝ) / (a.2.2 + 1 : ℕ)]

/-- A total computable sequence gives rational approximations with Euclidean error at most 2⁻ⁿ. -/
def IsComputablePoint (q : Plane) : Prop :=
  ∃ a : ℕ → (ℤ × ℕ) × (ℤ × ℕ), Computable a ∧
    ∀ n : ℕ, ‖rationalApproximation (a n) - q‖ ≤ (2 : ℝ)⁻¹ ^ n

/-- A computable direction is a computable point of the Euclidean unit circle. -/
def IsComputableDirection (v : Plane) : Prop :=
  ‖v‖ = 1 ∧ IsComputablePoint v

section Proofs

open Filter Topology

variable {B : Set Plane}

-- Along a direction `w` pointing strictly into the side where a smooth defining function grows,
-- the table contains `q + ε w` for all small `ε > 0`, and along a direction pointing strictly
-- out of it, the table contains none of them.
private theorem IsInwardUnitNormal.eventually_mem_iff {q n w : Plane}
    (h : IsInwardUnitNormal B q n) :
    (0 < inner ℝ n w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∈ B) ∧
      (inner ℝ n w < 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∉ B) := by
  obtain ⟨-, -, U, hU, hqU, f, hf, hfq, hfB, c, hc, hD⟩ := h
  have hdiff : DifferentiableAt ℝ f q :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqU)
  have hline : HasDerivAt (fun ε : ℝ => q + ε • w) w 0 := by
    simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w).const_add q
  have hcomp : HasDerivAt (f ∘ fun ε : ℝ => q + ε • w) (fderiv ℝ f q w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hdiff.hasFDerivAt hline (by simp)
  have hslope := hcomp.tendsto_slope_zero_right
  have hU' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), q + ε • w ∈ U := by
    have hcont : Tendsto (fun ε : ℝ => q + ε • w) (𝓝 0) (𝓝 q) := by
      simpa using hline.continuousAt.tendsto
    exact (hcont.eventually (hU.mem_nhds hqU)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  simp only [Function.comp_apply, zero_add, smul_eq_mul, zero_smul, add_zero, hfq,
    sub_zero] at hslope
  rw [hD] at hslope
  constructor
  · intro hw
    have hlim : 0 < c * inner ℝ n w := mul_pos hc hw
    filter_upwards [hslope.eventually (lt_mem_nhds hlim), hU', hpos] with ε hε hεU hε0
    have : 0 < f (q + ε • w) := by
      have := mul_pos hε0 hε
      rwa [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at this
    exact (hfB _ hεU).mpr this
  · intro hw
    have hlim : c * inner ℝ n w < 0 := mul_neg_of_pos_of_neg hc hw
    filter_upwards [hslope.eventually (gt_mem_nhds hlim), hU', hpos] with ε hε hεU hε0 hεB
    have h1 : 0 < f (q + ε • w) := (hfB _ hεU).mp hεB
    have h2 : ε * (ε⁻¹ * f (q + ε • w)) < 0 := mul_neg_of_pos_of_neg hε0 hε
    rw [← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul] at h2
    linarith

-- The inward unit normal at a boundary point is unique.
private theorem IsInwardUnitNormal.unique {q n₁ n₂ : Plane} (h₁ : IsInwardUnitNormal B q n₁)
    (h₂ : IsInwardUnitNormal B q n₂) : n₁ = n₂ := by
  by_contra hne
  have hn₁ : ‖n₁‖ = 1 := h₁.2.1
  have hn₂ : ‖n₂‖ = 1 := h₂.2.1
  have hlt : inner ℝ n₁ n₂ < 1 := by
    have hpos : 0 < ‖n₁ - n₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq := norm_sub_sq_real n₁ n₂
    rw [hn₁, hn₂] at hsq
    nlinarith [sq_pos_of_pos hpos]
  have hw₁ : 0 < inner ℝ n₁ (n₁ - n₂) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn₁]
    linarith
  have hw₂ : inner ℝ n₂ (n₁ - n₂) < 0 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hn₂, real_inner_comm]
    linarith
  obtain ⟨ε, hin, hout⟩ := ((h₁.eventually_mem_iff.1 hw₁).and (h₂.eventually_mem_iff.2 hw₂)).exists
  exact hout hin

-- Reflection in the line orthogonal to a unit vector is an involution.
private theorem reflect_reflect {n v : Plane} (hn : ‖n‖ = 1) :
    (v - (2 * inner ℝ v n) • n) - (2 * inner ℝ (v - (2 * inner ℝ v n) • n) n) • n = v := by
  have h : inner ℝ (v - (2 * inner ℝ v n) • n) n = - inner ℝ v n := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  rw [h, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

namespace RegularPath

-- Near a time at which the position lies in the (open) table, a regular path moves along a
-- straight line with constant velocity.
private theorem exists_straight (hB : IsOpen B) (γ : RegularPath B) {t : ℝ}
    (ht : t ∈ γ.timeDomain) (htB : γ.position t ∈ B) :
    ∃ ε > 0, ∀ u ∈ Ioo (t - ε) (t + ε), u ∈ γ.timeDomain ∧ γ.position u ∈ B ∧
      γ.position u = γ.position t + (u - t) • γ.velocity t ∧ γ.velocity u = γ.velocity t := by
  have hcont : ContinuousAt γ.position t :=
    γ.continuous_position.continuousAt (γ.open_timeDomain.mem_nhds ht)
  have hW : γ.timeDomain ∩ γ.position ⁻¹' B ∈ 𝓝 t :=
    Filter.inter_mem (γ.open_timeDomain.mem_nhds ht) (hcont.preimage_mem_nhds (hB.mem_nhds htB))
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.mp hW
  have hsub : ∀ u ∈ Ioo (t - ε') (t + ε'), u ∈ γ.timeDomain ∧ γ.position u ∈ B := by
    intro u hu
    have : u ∈ Metric.ball t ε' := by
      rw [Real.ball_eq_Ioo]
      exact hu
    exact hball this
  refine ⟨ε' / 2, by positivity, fun u hu => ?_⟩
  have ha := hsub (t - ε' / 2) ⟨by linarith, by linarith⟩
  have hb := hsub (t + ε' / 2) ⟨by linarith, by linarith⟩
  obtain ⟨-, hrest⟩ := γ.free_flight (t - ε' / 2) ha.1 (t + ε' / 2) hb.1 (by linarith)
    (fun s hs => (hsub s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
  obtain ⟨hqt, hvt⟩ := hrest t ⟨by linarith, by linarith⟩
  obtain ⟨hqu, hvu⟩ := hrest u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨(hsub u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1,
    (hsub u ⟨by linarith [hu.1], by linarith [hu.2]⟩).2, ?_, by rw [hvu, hvt]⟩
  rw [hqu, hqt, hvt]
  module

-- Two regular paths with the same position and velocity at a common time have the same
-- position and velocity at every common time.
private theorem eq_of_eq (hB : IsOpen B) (γ₁ γ₂ : RegularPath B) {s₀ : ℝ}
    (h₁ : s₀ ∈ γ₁.timeDomain) (h₂ : s₀ ∈ γ₂.timeDomain)
    (hq : γ₁.position s₀ = γ₂.position s₀) (hv : γ₁.velocity s₀ = γ₂.velocity s₀) :
    ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t := by
  set J := γ₁.timeDomain ∩ γ₂.timeDomain with hJ_def
  set A := {t | t ∈ J ∧ γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t}
    with hA_def
  have hJo : IsOpen J := γ₁.open_timeDomain.inter γ₂.open_timeDomain
  have hJc : IsPreconnected J :=
    (γ₁.interval_timeDomain.inter γ₂.interval_timeDomain).isPreconnected
  have hcases : ∀ t ∈ J, γ₁.position t ∈ B ∨ γ₁.position t ∈ frontier B := fun t ht => by
    have := γ₁.position_mem t ht.1
    rwa [closure_eq_self_union_frontier] at this
  -- Agreement at one time of `J` propagates to a neighbourhood of that time.
  have hopen : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro t ⟨htJ, hqt, hvt⟩
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hJo t htJ
    rcases hcases t htJ with hin | hfr
    · obtain ⟨ε₁, hε₁, h1⟩ := exists_straight hB γ₁ htJ.1 hin
      obtain ⟨ε₂, hε₂, h2⟩ := exists_straight hB γ₂ htJ.2 (hqt ▸ hin)
      refine ⟨min ε₀ (min ε₁ ε₂), by positivity, fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff, abs_lt] at hu
      have huJ : u ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1])
      have hu₁ := abs_lt.mp hu.2.1
      have hu₂ := abs_lt.mp hu.2.2
      obtain ⟨-, -, hq1, hv1⟩ := h1 u ⟨by linarith, by linarith⟩
      obtain ⟨-, -, hq2, hv2⟩ := h2 u ⟨by linarith, by linarith⟩
      exact ⟨huJ, by rw [hq1, hq2, hqt, hvt], by rw [hv1, hv2, hvt]⟩
    · obtain ⟨δ₁, hδ₁, i₁, o₁, n₁, -, -, hn₁, hr₁, -, hv₁, hb₁, ha₁⟩ :=
        γ₁.collision t htJ.1 hfr
      obtain ⟨δ₂, hδ₂, i₂, o₂, n₂, -, -, hn₂, hr₂, -, hv₂, hb₂, ha₂⟩ :=
        γ₂.collision t htJ.2 (hqt ▸ hfr)
      have hn : n₁ = n₂ := hn₁.unique (by rw [hqt]; exact hn₂)
      have ho : o₁ = o₂ := by rw [← hv₁, ← hv₂, hvt]
      have hi : i₁ = i₂ := by
        have e₁ : i₁ = o₁ - (2 * inner ℝ o₁ n₁) • n₁ := by rw [hr₁, reflect_reflect hn₁.2.1]
        have e₂ : i₂ = o₂ - (2 * inner ℝ o₂ n₂) • n₂ := by rw [hr₂, reflect_reflect hn₂.2.1]
        rw [e₁, e₂, ho, hn]
      refine ⟨min ε₀ (min δ₁ δ₂), by positivity, fun u hu => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff] at hu
      have huJ : u ∈ J := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hu.1)
      have hu₁ := abs_lt.mp hu.2.1
      have hu₂ := abs_lt.mp hu.2.2
      refine ⟨huJ, ?_⟩
      rcases lt_trichotomy u t with hut | rfl | hut
      · obtain ⟨-, hq1, hv1⟩ := hb₁ u ⟨huJ.1, by linarith, hut⟩
        obtain ⟨-, hq2, hv2⟩ := hb₂ u ⟨huJ.2, by linarith, hut⟩
        exact ⟨by rw [hq1, hq2, hqt, hi], by rw [hv1, hv2, hi]⟩
      · exact ⟨hqt, hvt⟩
      · obtain ⟨-, hq1, hv1⟩ := ha₁ u ⟨huJ.1, hut, by linarith⟩
        obtain ⟨-, hq2, hv2⟩ := ha₂ u ⟨huJ.2, hut, by linarith⟩
        exact ⟨by rw [hq1, hq2, hqt, ho], by rw [hv1, hv2, ho]⟩
  -- A limit of times of agreement inside `J` is a time of agreement.
  have hclosed : closure A ∩ J ⊆ A := by
    rintro t ⟨htc, htJ⟩
    have hqt : γ₁.position t = γ₂.position t := by
      have : (𝓝[A] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp htc
      have hc1 : Tendsto γ₁.position (𝓝[A] t) (𝓝 (γ₁.position t)) :=
        (γ₁.continuous_position.continuousAt
          (γ₁.open_timeDomain.mem_nhds htJ.1)).tendsto.mono_left nhdsWithin_le_nhds
      have hc2 : Tendsto γ₂.position (𝓝[A] t) (𝓝 (γ₂.position t)) :=
        (γ₂.continuous_position.continuousAt
          (γ₂.open_timeDomain.mem_nhds htJ.2)).tendsto.mono_left nhdsWithin_le_nhds
      have heq : γ₁.position =ᶠ[𝓝[A] t] γ₂.position :=
        eventually_nhdsWithin_of_forall fun u hu => hu.2.1
      exact tendsto_nhds_unique hc1 (hc2.congr' heq.symm)
    refine ⟨htJ, hqt, ?_⟩
    rcases hcases t htJ with hin | hfr
    · obtain ⟨ε₁, hε₁, h1⟩ := exists_straight hB γ₁ htJ.1 hin
      obtain ⟨ε₂, hε₂, h2⟩ := exists_straight hB γ₂ htJ.2 (hqt ▸ hin)
      obtain ⟨u, huA, hu⟩ := Metric.mem_closure_iff.mp htc (min ε₁ ε₂) (by positivity)
      rw [Real.dist_eq, lt_min_iff] at hu
      have hu₁ := abs_lt.mp hu.1
      have hu₂ := abs_lt.mp hu.2
      obtain ⟨-, -, -, hv1⟩ := h1 u ⟨by linarith, by linarith⟩
      obtain ⟨-, -, -, hv2⟩ := h2 u ⟨by linarith, by linarith⟩
      rw [← hv1, ← hv2, huA.2.2]
    · obtain ⟨δ₁, hδ₁, i₁, o₁, n₁, -, -, hn₁, hr₁, -, hv₁, hb₁, ha₁⟩ :=
        γ₁.collision t htJ.1 hfr
      obtain ⟨δ₂, hδ₂, i₂, o₂, n₂, -, -, hn₂, hr₂, -, hv₂, hb₂, ha₂⟩ :=
        γ₂.collision t htJ.2 (hqt ▸ hfr)
      have hn : n₁ = n₂ := hn₁.unique (by rw [hqt]; exact hn₂)
      obtain ⟨u, huA, hu⟩ := Metric.mem_closure_iff.mp htc (min δ₁ δ₂) (by positivity)
      rw [Real.dist_eq, lt_min_iff] at hu
      have hu₁ := abs_lt.mp hu.1
      have hu₂ := abs_lt.mp hu.2
      rcases lt_trichotomy u t with hut | rfl | hut
      · obtain ⟨-, -, hv1⟩ := hb₁ u ⟨huA.1.1, by linarith, hut⟩
        obtain ⟨-, -, hv2⟩ := hb₂ u ⟨huA.1.2, by linarith, hut⟩
        have hi : i₁ = i₂ := by rw [← hv1, ← hv2, huA.2.2]
        rw [hv₁, hv₂, hr₁, hr₂, hi, hn]
      · exact huA.2.2
      · obtain ⟨-, -, hv1⟩ := ha₁ u ⟨huA.1.1, hut, by linarith⟩
        obtain ⟨-, -, hv2⟩ := ha₂ u ⟨huA.1.2, hut, by linarith⟩
        rw [hv₁, hv₂, ← hv1, ← hv2, huA.2.2]
  -- `J` is connected, so the open and relatively closed set `A` is all of `J`.
  have hsub : J ⊆ A := by
    refine hJc.subset_left_of_subset_union hopen
      (hJo.inter (isClosed_closure (s := A)).isOpen_compl)
      ?_ ?_ ⟨s₀, ⟨h₁, h₂⟩, ⟨h₁, h₂⟩, hq, hv⟩
    · exact Set.disjoint_left.mpr fun u huA hu => hu.2 (subset_closure huA)
    · intro u hu
      by_cases huc : u ∈ closure A
      · exact Or.inl (hclosed ⟨huc, hu⟩)
      · exact Or.inr ⟨hu, huc⟩
  exact fun t ht => (hsub ht).2

-- A short straight segment through a point of the (open) table is a regular path.
private def segment (hB : IsOpen B) (q v : Plane) (hv : ‖v‖ = 1) (ε : ℝ)
    (hseg : ∀ s ∈ Ioo (-ε) ε, q + s • v ∈ B) : RegularPath B where
  timeDomain := Ioo (-ε) ε
  open_timeDomain := isOpen_Ioo
  interval_timeDomain := ordConnected_Ioo
  position := fun s => q + s • v
  velocity := fun _ => v
  continuous_position := (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  position_mem := fun s hs => subset_closure (hseg s hs)
  unit_speed := fun _ _ => hv
  avoids_singularities := fun s hs hsing =>
    Set.eq_empty_iff_forall_notMem.mp hB.inter_frontier_eq _ ⟨hseg s hs, hsing.1⟩
  free_flight := fun a _ b _ _ _ => ⟨by module, fun t _ => ⟨by module, rfl⟩⟩
  collision := fun s hs hfr =>
    (Set.eq_empty_iff_forall_notMem.mp hB.inter_frontier_eq _ ⟨hseg s hs, hfr⟩).elim

-- Every phase point evolves to itself in time zero.
private theorem evolves_zero (hB : IsOpen B) (z : PhaseSpace B) : Evolves B 0 z z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB z.val.1 z.property.1
  refine ⟨segment hB z.val.1 z.val.2 z.property.2 ε (fun s hs => hball ?_),
    ⟨by linarith, hε⟩, ⟨by linarith, hε⟩, by simp [segment], rfl, by simp [segment], rfl⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, z.property.2, mul_one,
    Real.norm_eq_abs, abs_lt]
  exact ⟨hs.1, hs.2⟩

-- The time shift `s ↦ γ (s + c)` of a regular path is a regular path.
private def shift (γ : RegularPath B) (c : ℝ) : RegularPath B where
  timeDomain := {s | s + c ∈ γ.timeDomain}
  open_timeDomain := γ.open_timeDomain.preimage (continuous_id.add continuous_const)
  interval_timeDomain := ⟨fun x hx y hy u hu =>
    γ.interval_timeDomain.out hx hy ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  position := fun s => γ.position (s + c)
  velocity := fun s => γ.velocity (s + c)
  continuous_position :=
    γ.continuous_position.comp (continuous_id.add continuous_const).continuousOn fun _ hs => hs
  position_mem := fun s hs => γ.position_mem _ hs
  unit_speed := fun s hs => γ.unit_speed _ hs
  avoids_singularities := fun s hs => γ.avoids_singularities _ hs
  free_flight := fun a ha b hb hab hB' => by
    obtain ⟨h1, h2⟩ := γ.free_flight (a + c) ha (b + c) hb (by linarith) fun t ht => by
      have := hB' (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa using this
    refine ⟨?_, fun t ht => ?_⟩
    · rw [h1, show b + c - (a + c) = b - a by ring]
    · obtain ⟨h3, h4⟩ := h2 (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h3, show t + c - (a + c) = t - a by ring]
      exact ⟨rfl, h4⟩
  collision := fun t ht hfr => by
    obtain ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, hb, ha⟩ := γ.collision (t + c) ht hfr
    refine ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hb (s + c) ⟨hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩
      refine ⟨h1, ?_, h3⟩
      rw [h2, show s + c - (t + c) = s - t by ring]
    · obtain ⟨h1, h2, h3⟩ := ha (s + c) ⟨hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩
      refine ⟨h1, ?_, h3⟩
      rw [h2, show s + c - (t + c) = s - t by ring]

open scoped Classical in
-- The position of the path glued from `γ₁` and `γ₂`.
private noncomputable def gluePosition (γ₁ γ₂ : RegularPath B) (t : ℝ) : Plane :=
  if t ∈ γ₁.timeDomain then γ₁.position t else γ₂.position t

open scoped Classical in
-- The velocity of the path glued from `γ₁` and `γ₂`.
private noncomputable def glueVelocity (γ₁ γ₂ : RegularPath B) (t : ℝ) : Plane :=
  if t ∈ γ₁.timeDomain then γ₁.velocity t else γ₂.velocity t

private theorem gluePosition_of_mem₁ {γ₁ γ₂ : RegularPath B} {t : ℝ}
    (ht : t ∈ γ₁.timeDomain) : gluePosition γ₁ γ₂ t = γ₁.position t := by
  simp [gluePosition, ht]

private theorem glueVelocity_of_mem₁ {γ₁ γ₂ : RegularPath B} {t : ℝ}
    (ht : t ∈ γ₁.timeDomain) : glueVelocity γ₁ γ₂ t = γ₁.velocity t := by
  simp [glueVelocity, ht]

private theorem gluePosition_of_mem₂ {γ₁ γ₂ : RegularPath B}
    (hagree : ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t)
    {t : ℝ} (ht : t ∈ γ₂.timeDomain) : gluePosition γ₁ γ₂ t = γ₂.position t := by
  by_cases h : t ∈ γ₁.timeDomain
  · rw [gluePosition_of_mem₁ h]
    exact (hagree t ⟨h, ht⟩).1
  · simp [gluePosition, h]

private theorem glueVelocity_of_mem₂ {γ₁ γ₂ : RegularPath B}
    (hagree : ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t)
    {t : ℝ} (ht : t ∈ γ₂.timeDomain) : glueVelocity γ₁ γ₂ t = γ₂.velocity t := by
  by_cases h : t ∈ γ₁.timeDomain
  · rw [glueVelocity_of_mem₁ h]
    exact (hagree t ⟨h, ht⟩).2
  · simp [glueVelocity, h]

-- Free flight of a regular path, transferred to functions equal to its position and velocity on
-- the closed time interval.
private theorem free_flight_transfer {P V : ℝ → Plane} (γ : RegularPath B) {a b : ℝ}
    (ha : a ∈ γ.timeDomain) (hb : b ∈ γ.timeDomain) (hab : a < b)
    (hP : ∀ t ∈ Icc a b, P t = γ.position t) (hV : ∀ t ∈ Icc a b, V t = γ.velocity t)
    (hB' : ∀ t ∈ Ioo a b, P t ∈ B) :
    P b = P a + (b - a) • V a ∧ ∀ t ∈ Ico a b, P t = P a + (t - a) • V a ∧ V t = V a := by
  obtain ⟨h1, h2⟩ := γ.free_flight a ha b hb hab fun t ht => by
    rw [← hP t (Ioo_subset_Icc_self ht)]
    exact hB' t ht
  have ea := hP a (left_mem_Icc.mpr hab.le)
  have eva := hV a (left_mem_Icc.mpr hab.le)
  refine ⟨by rw [hP b (right_mem_Icc.mpr hab.le), ea, eva, h1], fun t ht => ?_⟩
  obtain ⟨h3, h4⟩ := h2 t ht
  rw [hP t (Ico_subset_Icc_self ht), hV t (Ico_subset_Icc_self ht), ea, eva]
  exact ⟨h3, h4⟩

-- Free flight on `[a, m')` and on `[m, b]` with `a ≤ m < m'` gives free flight on `[a, b]`.
private theorem free_flight_concat {P V : ℝ → Plane} {a m m' b : ℝ} (ham : a ≤ m)
    (hmm' : m < m')
    (h1 : ∀ t ∈ Ico a m', P t = P a + (t - a) • V a ∧ V t = V a)
    (h2 : P b = P m + (b - m) • V m ∧ ∀ t ∈ Ico m b, P t = P m + (t - m) • V m ∧ V t = V m) :
    P b = P a + (b - a) • V a ∧ ∀ t ∈ Ico a b, P t = P a + (t - a) • V a ∧ V t = V a := by
  obtain ⟨hPm, hVm⟩ := h1 m ⟨ham, hmm'⟩
  refine ⟨by rw [h2.1, hPm, hVm]; module, fun t ht => ?_⟩
  by_cases htm : t < m'
  · exact h1 t ⟨ht.1, htm⟩
  · obtain ⟨hPt, hVt⟩ := h2.2 t ⟨by linarith [not_lt.mp htm], ht.2⟩
    exact ⟨by rw [hPt, hPm, hVm]; module, by rw [hVt, hVm]⟩

-- Free flight of a path glued from `γ` and `γ'` across the two time intervals.
private theorem free_flight_cross {P V : ℝ → Plane} (γ γ' : RegularPath B) {a b x : ℝ}
    (hP : ∀ t ∈ γ.timeDomain, P t = γ.position t) (hV : ∀ t ∈ γ.timeDomain, V t = γ.velocity t)
    (hP' : ∀ t ∈ γ'.timeDomain, P t = γ'.position t)
    (hV' : ∀ t ∈ γ'.timeDomain, V t = γ'.velocity t)
    (ha : a ∈ γ.timeDomain) (ha' : a ∉ γ'.timeDomain) (hb' : b ∈ γ'.timeDomain)
    (hb : b ∉ γ.timeDomain) (hx : x ∈ γ.timeDomain) (hx' : x ∈ γ'.timeDomain) (hab : a < b)
    (hB' : ∀ t ∈ Ioo a b, P t ∈ B) :
    P b = P a + (b - a) • V a ∧ ∀ t ∈ Ico a b, P t = P a + (t - a) • V a ∧ V t = V a := by
  have hax : a < x := by
    by_contra h
    exact ha' (γ'.interval_timeDomain.out hx' hb' ⟨not_lt.mp h, hab.le⟩)
  have hxb : x < b := by
    by_contra h
    exact hb (γ.interval_timeDomain.out ha hx ⟨hab.le, not_lt.mp h⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp γ.open_timeDomain x hx
  set m' := min (x + ε / 2) ((x + b) / 2) with hm'_def
  have hxm' : x < m' := lt_min (by linarith) (by linarith)
  have hm'x : m' - x < ε := by linarith [min_le_left (x + ε / 2) ((x + b) / 2)]
  have hm'b : m' < b := by linarith [min_le_right (x + ε / 2) ((x + b) / 2)]
  have hm' : m' ∈ γ.timeDomain := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hsub := γ.interval_timeDomain.out ha hm'
  have hsub' := γ'.interval_timeDomain.out hx' hb'
  have f1 := free_flight_transfer γ ha hm' (by linarith) (fun t ht => hP t (hsub ht))
    (fun t ht => hV t (hsub ht)) (fun t ht => hB' t ⟨ht.1, by linarith [ht.2]⟩)
  have f2 := free_flight_transfer γ' hx' hb' hxb (fun t ht => hP' t (hsub' ht))
    (fun t ht => hV' t (hsub' ht)) (fun t ht => hB' t ⟨by linarith [ht.1], ht.2⟩)
  exact free_flight_concat hax.le hxm' f1.2 f2

-- The collision clause of a regular path, transferred to functions equal to its position and
-- velocity on its time interval, for any set of times.
private theorem collision_transfer {P V : ℝ → Plane} (D : Set ℝ) (γ : RegularPath B) {t : ℝ}
    (ht : t ∈ γ.timeDomain) (hP : ∀ s ∈ γ.timeDomain, P s = γ.position s)
    (hV : ∀ s ∈ γ.timeDomain, V s = γ.velocity s) (hfr : P t ∈ frontier B) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ incoming outgoing n : Plane,
      ‖incoming‖ = 1 ∧ ‖outgoing‖ = 1 ∧ IsInwardUnitNormal B (P t) n ∧
      outgoing = incoming - (2 * inner ℝ incoming n) • n ∧
      InnerProductGeometry.angle (-incoming) n = InnerProductGeometry.angle outgoing n ∧
      V t = outgoing ∧
      (∀ s ∈ D ∩ Ioo (t - δ) t, P s ∈ B ∧ P s = P t + (s - t) • incoming ∧ V s = incoming) ∧
      (∀ s ∈ D ∩ Ioo t (t + δ), P s ∈ B ∧ P s = P t + (s - t) • outgoing ∧ V s = outgoing) := by
  rw [hP t ht] at hfr ⊢
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp γ.open_timeDomain t ht
  obtain ⟨δ, hδ, i, o, n, hi, ho, hn, hr, hang, hv, hb, ha⟩ := γ.collision t ht hfr
  refine ⟨min δ ε, lt_min hδ hε, i, o, n, hi, ho, hn, hr, hang, by rw [hV t ht, hv],
    fun s hs => ?_, fun s hs => ?_⟩
  · have hsI : s ∈ γ.timeDomain := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2.1, hs.2.2, min_le_right δ ε])
    obtain ⟨h1, h2, h3⟩ := hb s ⟨hsI, by linarith [hs.2.1, min_le_left δ ε], hs.2.2⟩
    rw [hP s hsI, hV s hsI]
    exact ⟨h1, h2, h3⟩
  · have hsI : s ∈ γ.timeDomain := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.2.1, hs.2.2, min_le_right δ ε])
    obtain ⟨h1, h2, h3⟩ := ha s ⟨hsI, hs.2.1, by linarith [hs.2.2, min_le_left δ ε]⟩
    rw [hP s hsI, hV s hsI]
    exact ⟨h1, h2, h3⟩

-- Two regular paths that agree on the overlap of their time intervals, which is nonempty, glue
-- to a regular path on the union.
private noncomputable def glue (γ₁ γ₂ : RegularPath B)
    (hagree : ∀ t ∈ γ₁.timeDomain ∩ γ₂.timeDomain,
      γ₁.position t = γ₂.position t ∧ γ₁.velocity t = γ₂.velocity t)
    (hne : (γ₁.timeDomain ∩ γ₂.timeDomain).Nonempty) : RegularPath B where
  timeDomain := γ₁.timeDomain ∪ γ₂.timeDomain
  open_timeDomain := γ₁.open_timeDomain.union γ₂.open_timeDomain
  interval_timeDomain := by
    obtain ⟨x, hx₁, hx₂⟩ := hne
    exact isPreconnected_iff_ordConnected.mp (IsPreconnected.union x hx₁ hx₂
      γ₁.interval_timeDomain.isPreconnected γ₂.interval_timeDomain.isPreconnected)
  position := gluePosition γ₁ γ₂
  velocity := glueVelocity γ₁ γ₂
  continuous_position := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases ht with h | h
    · exact (γ₁.continuous_position.continuousAt (γ₁.open_timeDomain.mem_nhds h)).congr
        (Filter.eventually_of_mem (γ₁.open_timeDomain.mem_nhds h)
          fun u hu => (gluePosition_of_mem₁ hu).symm)
    · exact (γ₂.continuous_position.continuousAt (γ₂.open_timeDomain.mem_nhds h)).congr
        (Filter.eventually_of_mem (γ₂.open_timeDomain.mem_nhds h)
          fun u hu => (gluePosition_of_mem₂ hagree hu).symm)
  position_mem := by
    rintro t (h | h)
    · rw [gluePosition_of_mem₁ h]
      exact γ₁.position_mem t h
    · rw [gluePosition_of_mem₂ hagree h]
      exact γ₂.position_mem t h
  unit_speed := by
    rintro t (h | h)
    · rw [glueVelocity_of_mem₁ h]
      exact γ₁.unit_speed t h
    · rw [glueVelocity_of_mem₂ hagree h]
      exact γ₂.unit_speed t h
  avoids_singularities := by
    rintro t (h | h)
    · rw [gluePosition_of_mem₁ h]
      exact γ₁.avoids_singularities t h
    · rw [gluePosition_of_mem₂ hagree h]
      exact γ₂.avoids_singularities t h
  free_flight := by
    intro a ha b hb hab hB'
    have hP₁ : ∀ t ∈ γ₁.timeDomain, gluePosition γ₁ γ₂ t = γ₁.position t :=
      fun _ ht => gluePosition_of_mem₁ ht
    have hV₁ : ∀ t ∈ γ₁.timeDomain, glueVelocity γ₁ γ₂ t = γ₁.velocity t :=
      fun _ ht => glueVelocity_of_mem₁ ht
    have hP₂ : ∀ t ∈ γ₂.timeDomain, gluePosition γ₁ γ₂ t = γ₂.position t :=
      fun _ ht => gluePosition_of_mem₂ hagree ht
    have hV₂ : ∀ t ∈ γ₂.timeDomain, glueVelocity γ₁ γ₂ t = γ₂.velocity t :=
      fun _ ht => glueVelocity_of_mem₂ hagree ht
    by_cases hab₁ : a ∈ γ₁.timeDomain ∧ b ∈ γ₁.timeDomain
    · have hsub := γ₁.interval_timeDomain.out hab₁.1 hab₁.2
      exact free_flight_transfer γ₁ hab₁.1 hab₁.2 hab (fun t ht => hP₁ t (hsub ht))
        (fun t ht => hV₁ t (hsub ht)) hB'
    by_cases hab₂ : a ∈ γ₂.timeDomain ∧ b ∈ γ₂.timeDomain
    · have hsub := γ₂.interval_timeDomain.out hab₂.1 hab₂.2
      exact free_flight_transfer γ₂ hab₂.1 hab₂.2 hab (fun t ht => hP₂ t (hsub ht))
        (fun t ht => hV₂ t (hsub ht)) hB'
    obtain ⟨x, hx₁, hx₂⟩ := hne
    by_cases ha₁ : a ∈ γ₁.timeDomain
    · have hb₁ : b ∉ γ₁.timeDomain := fun hb₁ => hab₁ ⟨ha₁, hb₁⟩
      have hb₂ : b ∈ γ₂.timeDomain := hb.resolve_left hb₁
      have ha₂ : a ∉ γ₂.timeDomain := fun ha₂ => hab₂ ⟨ha₂, hb₂⟩
      exact free_flight_cross γ₁ γ₂ hP₁ hV₁ hP₂ hV₂ ha₁ ha₂ hb₂ hb₁ hx₁ hx₂ hab hB'
    · have ha₂ : a ∈ γ₂.timeDomain := ha.resolve_left ha₁
      have hb₂ : b ∉ γ₂.timeDomain := fun hb₂ => hab₂ ⟨ha₂, hb₂⟩
      have hb₁ : b ∈ γ₁.timeDomain := hb.resolve_right hb₂
      exact free_flight_cross γ₂ γ₁ hP₂ hV₂ hP₁ hV₁ ha₂ ha₁ hb₁ hb₂ hx₂ hx₁ hab hB'
  collision := by
    intro t ht hfr
    rcases ht with h | h
    · exact collision_transfer _ γ₁ h (fun _ hs => gluePosition_of_mem₁ hs)
        (fun _ hs => glueVelocity_of_mem₁ hs) hfr
    · exact collision_transfer _ γ₂ h (fun _ hs => gluePosition_of_mem₂ hagree hs)
        (fun _ hs => glueVelocity_of_mem₂ hagree hs) hfr

end RegularPath

end Proofs

/-- **Billiard tables carry billiard flows.** Every billiard table `B` has a billiard flow:
`BilliardFlow B` is nonempty. Only the openness of `B` is used.

Source: derived here, for the billiard flow of E. Miranda and I. Ramos, "Two-dimensional
billiards are Turing complete", arXiv:2512.19156v5, Section 2.1, pp. 3–4, which is described
there for a domain in the plane, by following the free motion until the first collision with the
boundary, applying the reflection law and iterating, and is left undefined at singular points of
the boundary. -/
public theorem billiard_flow (B : Set Plane) (_hB : IsBilliardTable B) :
    Nonempty (BilliardFlow B) := by
  classical
  have hB : IsOpen B := _hB.1
  -- Evolution in time `t` from a phase point has at most one end point.
  have hdet : ∀ (t : ℝ) (z z₁ z₂ : PhaseSpace B),
      Evolves B t z z₁ → Evolves B t z z₂ → z₁ = z₂ := by
    rintro t z z₁ z₂ ⟨γ₁, h0₁, ht₁, hq₁, hv₁, hqt₁, hvt₁⟩ ⟨γ₂, h0₂, ht₂, hq₂, hv₂, hqt₂, hvt₂⟩
    obtain ⟨hq, hv⟩ := RegularPath.eq_of_eq hB γ₁ γ₂ h0₁ h0₂ (hq₁.trans hq₂.symm)
      (hv₁.trans hv₂.symm) t ⟨ht₁, ht₂⟩
    exact Subtype.ext (Prod.ext (hqt₁.symm.trans (hq.trans hqt₂))
      (hvt₁.symm.trans (hv.trans hvt₂)))
  have hgraph : ∀ (t : ℝ) (z z' : PhaseSpace B),
      z' ∈ (⟨∃ z'', Evolves B t z z'', fun h => Classical.choose h⟩ : Part (PhaseSpace B)) ↔
        Evolves B t z z' := by
    intro t z z'
    constructor
    · rintro ⟨h, rfl⟩
      exact Classical.choose_spec h
    · intro h
      exact ⟨⟨z', h⟩, hdet t z _ _ (Classical.choose_spec ⟨z', h⟩) h⟩
  refine ⟨{ evolve := fun t z => ⟨∃ z'', Evolves B t z z'', fun h => Classical.choose h⟩
            graph := hgraph
            zero := fun z => (hgraph 0 z z).mpr (RegularPath.evolves_zero hB z)
            compose := ?_
            reverse := ?_ }⟩
  · intro s t z z' z'' h₁ h₂
    rw [hgraph] at h₁ h₂ ⊢
    obtain ⟨γ₁, h0₁, hs₁, hq₁, hv₁, hqs₁, hvs₁⟩ := h₁
    obtain ⟨γ₂, h0₂, ht₂, hq₂, hv₂, hqt₂, hvt₂⟩ := h₂
    have hs₂ : s ∈ (γ₂.shift (-s)).timeDomain := by
      change s + -s ∈ γ₂.timeDomain
      simpa using h0₂
    have hst₂ : s + t ∈ (γ₂.shift (-s)).timeDomain := by
      change s + t + -s ∈ γ₂.timeDomain
      simpa using ht₂
    have hagree := RegularPath.eq_of_eq hB γ₁ (γ₂.shift (-s)) hs₁ hs₂
      (by rw [hqs₁]; change _ = γ₂.position (s + -s); simp [hq₂])
      (by rw [hvs₁]; change _ = γ₂.velocity (s + -s); simp [hv₂])
    refine ⟨RegularPath.glue γ₁ (γ₂.shift (-s)) hagree ⟨s, hs₁, hs₂⟩, Or.inl h0₁, Or.inr hst₂,
      ?_, ?_, ?_, ?_⟩
    · change RegularPath.gluePosition γ₁ (γ₂.shift (-s)) 0 = _
      rw [RegularPath.gluePosition_of_mem₁ h0₁, hq₁]
    · change RegularPath.glueVelocity γ₁ (γ₂.shift (-s)) 0 = _
      rw [RegularPath.glueVelocity_of_mem₁ h0₁, hv₁]
    · change RegularPath.gluePosition γ₁ (γ₂.shift (-s)) (s + t) = _
      rw [RegularPath.gluePosition_of_mem₂ hagree hst₂]
      change γ₂.position (s + t + -s) = _
      simpa using hqt₂
    · change RegularPath.glueVelocity γ₁ (γ₂.shift (-s)) (s + t) = _
      rw [RegularPath.glueVelocity_of_mem₂ hagree hst₂]
      change γ₂.velocity (s + t + -s) = _
      simpa using hvt₂
  · intro t z z' h
    rw [hgraph] at h ⊢
    obtain ⟨γ, h0, ht, hq, hv, hqt, hvt⟩ := h
    refine ⟨γ.shift t, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 0 + t ∈ γ.timeDomain
      simpa using ht
    · change -t + t ∈ γ.timeDomain
      simpa using h0
    · change γ.position (0 + t) = _
      simpa using hqt
    · change γ.velocity (0 + t) = _
      simpa using hvt
    · change γ.position (-t + t) = _
      simpa using hq
    · change γ.velocity (-t + t) = _
      simpa using hv

end WantedExt.Dynamics.BilliardTablesAndFlows
