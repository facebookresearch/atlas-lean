/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transient tolerance and graph order at time zero

Tolerance compares two trajectories at a common positive time. Graph order instead compares
points with equal first coordinates at possibly different times. For the inhibition criterion,
including the initial time matters: a pair initially tied in its first coordinate can exhibit
tolerance immediately. The counterexample and repaired criterion distinguish those conventions.
-/

@[expose] public section

open Filter Set Topology

namespace TransientCompetition

/-- The pre-conditioned trajectory `ψ` exhibits tolerance relative to the reference trajectory
`φ` if its first coordinate is strictly smaller at some common time `t > 0`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 2.3. -/
def ExhibitsTolerance (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∃ t > 0, (ψ t).1 < (φ t).1

/-- On a set `S` of times, the graph of `ψ` is bounded below by that of `φ` if at every pair
`s,t ∈ S` with equal first coordinates, the second coordinate of `ψ t` exceeds that of `φ s`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 3.13 uses `S = (0,∞)`; the time set is generalized
here so as to distinguish it from `[0,∞)`. -/
def GraphBoundedBelowOn (S : Set ℝ) (φ ψ : ℝ → ℝ × ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, (φ s).1 = (ψ t).1 → (φ s).2 < (ψ t).2

/-- In a region of inhibition `Ω` in the closed first quadrant, the first velocity `f` is
nonincreasing in the second coordinate on every vertical slice of `Ω`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Definition 3.12 (weak monotonicity). -/
def IsInhibitionRegion (f : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ Ω, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ ∀ p ∈ Ω, ∀ q ∈ Ω,
    p.1 = q.1 → p.2 ≤ q.2 → f q ≤ f p

/-- For continuous reference and pre-conditioned trajectories `φ,ψ`, the set of positive
common times at which the first coordinate of `ψ` is strictly below that of `φ` is open.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, openness assertion of Proposition 2.5. -/
theorem isOpen_toleranceTimes {φ ψ : ℝ → ℝ × ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    IsOpen {t : ℝ | 0 < t ∧ (ψ t).1 < (φ t).1} :=
  isOpen_Ioi.inter (isOpen_lt hψ.fst hφ.fst)

/-- If `φ t = ψ (t + δ)` for all nonnegative times, with `δ > 0`, and the first coordinate
of `ψ` is nonincreasing on nonnegative times, `ψ` cannot exhibit tolerance relative to `φ`.

Sources: Day, Rubin and Chow, *Competition between transients in the rate of approach to a
fixed point*, arXiv:0804.0248v1, Proposition 3.1, expressed using its forward time shift. -/
theorem not_exhibitsTolerance_of_timeShift {φ ψ : ℝ → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hshift : ∀ t ≥ 0, φ t = ψ (t + δ)) (hψ : AntitoneOn (fun t => (ψ t).1) (Ici 0)) :
    ¬ ExhibitsTolerance φ ψ := by
  rintro ⟨t, ht, hlt⟩
  rw [hshift t ht.le] at hlt
  exact hlt.not_ge (hψ ht.le (add_nonneg ht.le hδ.le) (le_add_of_nonneg_right hδ.le))

/-- Suppose `φ` and `ψ` stay in the closed first quadrant at nonnegative times, and their first
coordinates have derivatives `f (φ t)` and `f (ψ t)` on `[0,∞)` (one-sided at zero). Suppose
`φ₁(0) ≤ ψ₁(0)`, the graph of `ψ` lies strictly above that of `φ` at equal first coordinates
for every pair of **nonnegative** times, and `ψ₁(τ) < φ₁(τ)` at some positive time. Then at
some common time `t ≥ 0` their first coordinates agree and an inhibition region contains both
points: on each vertical slice of this subset of the quadrant `f` is nonincreasing. A two-point
subset suffices; the region is not asserted to have interior.

Sources: derived here as a repair of Day, Rubin and Chow, *Competition between transients in
the rate of approach to a fixed point*, arXiv:0804.0248v1, Proposition 3.14. The modification to
Definition 3.13 includes zero; convergence to a stable node is not needed for the implication. -/
theorem exists_inhibitionRegion_of_tolerance {φ ψ : ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hφ : ∀ t ≥ 0, HasDerivWithinAt (fun s => (φ s).1) (f (φ t)) (Ici 0) t)
    (hψ : ∀ t ≥ 0, HasDerivWithinAt (fun s => (ψ s).1) (f (ψ t)) (Ici 0) t)
    (hqφ : ∀ t ≥ 0, 0 ≤ (φ t).1 ∧ 0 ≤ (φ t).2)
    (hqψ : ∀ t ≥ 0, 0 ≤ (ψ t).1 ∧ 0 ≤ (ψ t).2)
    (h₀ : (φ 0).1 ≤ (ψ 0).1) (hgraph : GraphBoundedBelowOn (Ici 0) φ ψ)
    (htol : ExhibitsTolerance φ ψ) :
    ∃ t ≥ 0, (φ t).1 = (ψ t).1 ∧ ∃ Ω, IsInhibitionRegion f Ω ∧ φ t ∈ Ω ∧ ψ t ∈ Ω := by
  obtain ⟨τ, hτ, hlt⟩ := htol
  -- Otherwise the strict derivative comparison at every contact would preserve the initial order.
  have hcross : ∃ t ∈ Ico 0 τ, (φ t).1 = (ψ t).1 ∧ f (ψ t) ≤ f (φ t) := by
    by_contra hn
    apply hlt.not_ge
    apply image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => (φ t).1)
      (B := fun t => (ψ t).1) (f' := fun t => f (φ t)) (B' := fun t => f (ψ t))
      (a := 0) (b := τ) _ _ h₀ _ _ _ (right_mem_Icc.mpr hτ.le)
    · exact fun t ht => (hφ t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    · exact fun t ht => (hφ t ht.1).mono (Ici_subset_Ici.mpr ht.1)
    · exact fun t ht => (hψ t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    · exact fun t ht => (hψ t ht.1).mono (Ici_subset_Ici.mpr ht.1)
    · exact fun t ht heq => lt_of_not_ge fun hle => hn ⟨t, ht, heq, hle⟩
  obtain ⟨t, ht, heq, hvel⟩ := hcross
  have hltY := hgraph t ht.1 t ht.1 heq
  refine ⟨t, ht.1, heq, {φ t, ψ t}, ⟨?_, ?_⟩, by simp, by simp⟩
  · intro p hp
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hp : p = φ t ∨ p = ψ t) with
      rfl | rfl
    · exact hqφ t ht.1
    · exact hqψ t ht.1
  · intro p hp q hq _ hle
    simp only [mem_insert_iff, mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact le_rfl
    · exact hvel
    · exact (hltY.not_ge hle).elim
    · exact le_rfl

-- The flow of the triangular system from an arbitrary point `(x,y)`.
private noncomputable def orbit (x y t : ℝ) : ℝ × ℝ :=
  let u := Real.exp (-t)
  ((x + y) * u - y * (u * u), y * (u * u))

private theorem orbit_zero (x y : ℝ) : orbit x y 0 = (x, y) := by simp [orbit]

private theorem orbit_solves (x y t : ℝ) :
    HasDerivAt (orbit x y) ((orbit x y t).2 - (orbit x y t).1, -2 * (orbit x y t).2) t := by
  have hu : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have hs := (hu.mul hu).const_mul y
  have h := (((hu.const_mul (x + y)).sub hs).prodMk hs)
  convert h using 1
  · funext s
    rfl
  · apply Prod.ext <;> dsimp [orbit] <;> ring

private theorem orbit_tendsto (x y : ℝ) : Tendsto (orbit x y) atTop (𝓝 (0, 0)) := by
  have hu := Real.tendsto_exp_neg_atTop_nhds_zero
  have hs := (hu.mul hu).const_mul y
  unfold orbit
  simpa using (((hu.const_mul (x + y)).sub hs).prodMk_nhds hs)

private theorem orbit_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ (orbit x y t).1 ∧ 0 ≤ (orbit x y t).2 := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  change 0 ≤ (x + y) * u - y * (u * u) ∧ 0 ≤ y * (u * u)
  constructor
  · nlinarith [mul_nonneg hx hu.le, mul_nonneg (mul_nonneg hy hu.le) (sub_nonneg.mpr hu')]
  · exact mul_nonneg hy (mul_nonneg hu.le hu.le)

private theorem strict_comparison {t : ℝ} (ht : 0 < t) : (orbit 1 1 t).1 < (orbit 1 4 t).1 := by
  let u := Real.exp (-t)
  have hu : 0 < u := Real.exp_pos _
  have hu' : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  change (1 + 1) * u - 1 * (u * u) < (1 + 4) * u - 4 * (u * u)
  nlinarith [mul_pos hu (sub_pos.mpr hu')]

private theorem graph_order : GraphBoundedBelowOn (Ioi 0) (orbit 1 4) (orbit 1 1) := by
  intro s hs t ht heq
  let u := Real.exp (-t)
  let v := Real.exp (-s)
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hv : v < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hv₀ : 0 < v := Real.exp_pos _
  change (1 + 4) * v - 4 * (v * v) = (1 + 1) * u - 1 * (u * u) at heq
  -- The pre-conditioned abscissa is strictly below one, hence the matching reference point
  -- lies on the returning branch `v < 1/4` of `x = 5v - 4v²`.
  have hv₄ : 4 * v < 1 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hn),
      mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu)]
  have hsep : 2 * v < u := by
    by_contra! hn
    have hpos : 0 ≤ 2 - u - 2 * v := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hpos]
  change 4 * (v * v) < 1 * (u * u)
  nlinarith [mul_pos (sub_pos.mpr hsep) (show 0 < u + 2 * v by linarith)]

private theorem no_region {s t : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsInhibitionRegion (fun p => p.2 - p.1) Ω) (hr : orbit 1 4 s ∈ Ω)
    (hp : orbit 1 1 t ∈ Ω) (heq : (orbit 1 4 s).1 = (orbit 1 1 t).1) : False := by
  have hy : (orbit 1 4 s).2 = (orbit 1 1 t).2 := by
    rcases le_total (orbit 1 4 s).2 (orbit 1 1 t).2 with h | h
    · have h' := hΩ.2 _ hr _ hp heq h
      dsimp only at h'
      linarith
    · have h' := hΩ.2 _ hp _ hr heq.symm h
      dsimp only at h'
      linarith
  let u := Real.exp (-t)
  let v := Real.exp (-s)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  change 4 * (v * v) = 1 * (u * u) at hy
  change (1 + 4) * v - 4 * (v * v) = (1 + 1) * u - 1 * (u * u) at heq
  have hz : (u - 2 * v) * (u + 2 * v) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h <;> linarith

/-- The system `x' = y - x, y' = -2y` has trajectories `φ,ψ` starting at `(1,4),(1,1)`
respectively, staying in the closed first quadrant for nonnegative time and tending to `(0,0)`
at infinity. On strictly positive times, `ψ` lies above `φ` at equal first coordinates, even
though `ψ₁(t) < φ₁(t)` at every common `t > 0`. No inhibition region for `f(x,y) = y - x`
contains equal-abscissa points of the two trajectories, even at arbitrary real times.

Sources: counterexample derived here to Day, Rubin and Chow, *Competition between transients
in the rate of approach to a fixed point*, arXiv:0804.0248v1, Proposition 3.14, with the
strictly positive graph-comparison times of Definition 3.13 and the weak initial ordering (A3). -/
theorem positiveTimeGraphOrder_counterexample : ∃ φ ψ : ℝ → ℝ × ℝ,
    φ 0 = (1, 4) ∧ ψ 0 = (1, 1) ∧
    (∀ γ ∈ ({φ, ψ} : Set (ℝ → ℝ × ℝ)),
      (∀ t, HasDerivAt γ ((γ t).2 - (γ t).1, -2 * (γ t).2) t) ∧
      Tendsto γ atTop (𝓝 (0, 0)) ∧ ∀ t ≥ 0, 0 ≤ (γ t).1 ∧ 0 ≤ (γ t).2) ∧
    GraphBoundedBelowOn (Ioi 0) φ ψ ∧ (∀ t > 0, (ψ t).1 < (φ t).1) ∧
    ¬ ∃ (Ω : Set (ℝ × ℝ)) (s t : ℝ), IsInhibitionRegion (fun p => p.2 - p.1) Ω ∧
      φ s ∈ Ω ∧ ψ t ∈ Ω ∧ (φ s).1 = (ψ t).1 := by
  refine ⟨orbit 1 4, orbit 1 1, orbit_zero 1 4, orbit_zero 1 1, ?_, graph_order,
    fun _ ht => strict_comparison ht, ?_⟩
  · intro γ hγ
    simp only [mem_insert_iff, mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · exact ⟨orbit_solves 1 4, orbit_tendsto 1 4,
        fun _ ht => orbit_nonneg zero_le_one (by norm_num) ht⟩
    · exact ⟨orbit_solves 1 1, orbit_tendsto 1 1,
        fun _ ht => orbit_nonneg zero_le_one zero_le_one ht⟩
  · rintro ⟨Ω, s, t, hΩ, hr, hp, heq⟩
    exact no_region hΩ hr hp heq

end TransientCompetition
