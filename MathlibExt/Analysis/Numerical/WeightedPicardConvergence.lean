/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-!
# Picard convergence with coordinate weights

A weighted pointwise contraction gives a fixed point in the class of states
at finite weighted distance from the starting state whenever its first step
has such a bound. Each coordinate space can have its own metric, and the
weights may vanish or be unbounded. No metric on the full product or division
by the coordinate weights is needed.
-/

public section

open Filter Topology Function

variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

/-- Starting at `x₀`, a weighted contraction with a bounded first step converges
in every complete coordinate space. Its limit has a geometric error bound and
is the only fixed point at finite weighted distance from `x₀`. -/
theorem exists_fixed_of_weighted_picard [∀ i, CompleteSpace (X i)]
    (T : (∀ i, X i) → (∀ i, X i)) (p : ι → ℝ) (x₀ : ∀ i, X i)
    {q E : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hE : 0 ≤ E)
    (contract : ∀ (u v : ∀ i, X i) (C : ℝ), 0 ≤ C →
      (∀ i, dist (u i) (v i) ≤ C * p i) → ∀ i, dist (T u i) (T v i) ≤ (q * C) * p i)
    (initial : ∀ i, dist (T x₀ i) (x₀ i) ≤ E * p i) :
    ∃ u : ∀ i, X i,
      T u = u ∧ (∀ i, Tendsto (fun n ↦ (T^[n]) x₀ i) atTop (𝓝 (u i))) ∧
      (∀ n i, dist ((T^[n]) x₀ i) (u i) ≤ (E * q ^ n / (1 - q)) * p i) ∧
      ∀ z : ∀ i, X i, T z = z →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ i, dist (x₀ i) (z i) ≤ C * p i) → z = u := by
  let v (n : ℕ) := T^[n] x₀
  have step (n : ℕ) : v (n + 1) = T (v n) := iterate_succ_apply' T n x₀
  have increments (n : ℕ) : ∀ i, dist (v n i) (v (n + 1) i) ≤ (E * q ^ n) * p i := by
    induction n with
    | zero =>
      intro i
      rw [step 0, pow_zero, mul_one, dist_comm]
      exact initial i
    | succ n ih =>
      intro i
      calc
        dist (v (n + 1) i) (v (n + 1 + 1) i) = dist (T (v n) i) (T (v (n + 1)) i) :=
          congrArg₂ dist (congrFun (step n) i) (congrFun (step (n + 1)) i)
        _ ≤ (q * (E * q ^ n)) * p i := contract _ _ _ (mul_nonneg hE (pow_nonneg hq n)) ih i
        _ = _ := by rw [pow_succ]; ring
  have geom (i : ι) (n : ℕ) : dist (v n i) (v (n + 1) i) ≤ (E * p i) * q ^ n := by
    calc
      _ ≤ (E * q ^ n) * p i := increments n i
      _ = _ := by ring
  have hasLimit (i : ι) : ∃ a : X i, Tendsto (fun n ↦ v n i) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (E * p i) hq1 (geom i))
  choose u limit using hasLimit
  let rate (n : ℕ) := E * q ^ n / (1 - q)
  have rate_nonneg (n : ℕ) : 0 ≤ rate n :=
    div_nonneg (mul_nonneg hE (pow_nonneg hq n)) (sub_pos.mpr hq1).le
  have errorBound (n : ℕ) (i : ι) : dist (v n i) (u i) ≤ rate n * p i := by
    calc
      _ ≤ (E * p i) * q ^ n / (1 - q) :=
        dist_le_of_le_geometric_of_tendsto q (E * p i) hq1 (geom i) (limit i) n
      _ = _ := by simp only [rate, div_eq_mul_inv]; ring
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1
  have rate_limit : Tendsto rate atTop (𝓝 0) := by
    simpa only [rate, div_eq_mul_inv, mul_zero, zero_mul] using
      (power.const_mul E).mul_const ((1 - q)⁻¹)
  have fixed : T u = u := by
    funext i
    have shifted : Tendsto (fun n ↦ v (n + 1) i) atTop (𝓝 (u i)) :=
      (limit i).comp (tendsto_add_atTop_nat 1)
    have mapped : Tendsto (fun n ↦ T (v n) i) atTop (𝓝 (T u i)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ contract _ _ _ (rate_nonneg n) (errorBound n) i)
      simpa only [mul_zero, zero_mul] using (rate_limit.const_mul q).mul_const (p i)
    exact tendsto_nhds_unique mapped (by simpa only [step] using shifted)
  refine ⟨u, fixed, limit, errorBound, ?_⟩
  intro z hz ⟨C, hC, hstart⟩
  have close (n : ℕ) : ∀ i, dist (v n i) (z i) ≤ (q ^ n * C) * p i := by
    induction n with
    | zero =>
      intro i
      rw [pow_zero, one_mul]
      exact hstart i
    | succ n ih =>
      intro i
      calc
        dist (v (n + 1) i) (z i) = dist (T (v n) i) (T z i) := by rw [step, hz]
        _ ≤ (q * (q ^ n * C)) * p i := contract _ _ _ (mul_nonneg (pow_nonneg hq n) hC) ih i
        _ = _ := by rw [pow_succ]; ring
  funext i
  have converge : Tendsto (fun n ↦ v n i) atTop (𝓝 (z i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ close n i)
    simpa only [zero_mul] using (power.mul_const C).mul_const (p i)
  exact tendsto_nhds_unique converge (limit i)
