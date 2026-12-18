/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Inexact Picard iteration with coordinate weights

For a map that contracts weighted coordinate distances, a bounded tail of
step errors gives an eventual radius about a supplied fixed state. The
radius is measured against the same coordinate weights, which may vanish
or be unbounded. If the scalar error allowance tends to zero, the inexact
iterates converge at every coordinate; summability is not needed.
-/

public section

open Filter Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- `T` contracts every finite bound of the form `C * p i` on coordinate distances. -/
def ContractsCoordinateBounds (T : (∀ i, X i) → (∀ i, X i)) (p : ι → ℝ) (q : ℝ) : Prop :=
  ∀ (u v : ∀ i, X i) (C : ℝ), 0 ≤ C → (∀ i, dist (u i) (v i) ≤ C * p i) →
    ∀ i, dist (T u i) (T v i) ≤ (q * C) * p i

/-- Establish the weighted contraction by proving the bound for each pair and coefficient. -/
theorem ContractsCoordinateBounds.of_bound {T : (∀ i, X i) → (∀ i, X i)} {p : ι → ℝ} {q : ℝ}
    (h : ∀ (u v : ∀ i, X i) (C : ℝ), 0 ≤ C → (∀ i, dist (u i) (v i) ≤ C * p i) →
      ∀ i, dist (T u i) (T v i) ≤ (q * C) * p i) : ContractsCoordinateBounds T p q := h

private theorem inexact_step_bound (T : (∀ i, X i) → (∀ i, X i)) (p : ι → ℝ)
    (z : ∀ i, X i) (x : ℕ → ∀ i, X i) (e : ℕ → ℝ) {q C : ℝ}
    (contract : ContractsCoordinateBounds T p q) (fixed : T z = z)
    (error : ∀ n i, dist (x (n + 1) i) (T (x n) i) ≤ e n * p i)
    (n : ℕ) (hC : 0 ≤ C) (bound : ∀ i, dist (x n i) (z i) ≤ C * p i) (i : ι) :
    dist (x (n + 1) i) (z i) ≤ (q * C + e n) * p i := by
  have mapped := contract (x n) z C hC bound i
  rw [fixed] at mapped
  calc
    _ ≤ dist (x (n + 1) i) (T (x n) i) + dist (T (x n) i) (z i) := dist_triangle _ _ _
    _ ≤ e n * p i + (q * C) * p i := add_le_add (error n i) mapped
    _ = _ := by ring

/-- Starting at time `N` with distance bounded by `A * p`, a tail error allowance
`η * p` gives a geometric transient plus the radius `η / (1 - q)`, scaled by `p`. -/
theorem dist_le_inexact_weighted_picard_restart (T : (∀ i, X i) → (∀ i, X i)) (p : ι → ℝ)
    (z : ∀ i, X i) (x : ℕ → ∀ i, X i) (e : ℕ → ℝ) {q A η : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hp : ∀ i, 0 ≤ p i) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (contract : ContractsCoordinateBounds T p q) (fixed : T z = z)
    (error : ∀ n i, dist (x (n + 1) i) (T (x n) i) ≤ e n * p i)
    (N : ℕ) (initial : ∀ i, dist (x N i) (z i) ≤ A * p i) (tail : ∀ n ≥ N, e n ≤ η)
    (d : ℕ) (i : ι) : dist (x (N + d) i) (z i) ≤ (q ^ d * A + η / (1 - q)) * p i := by
  let L := η / (1 - q)
  have den : 0 < 1 - q := sub_pos.mpr hq1
  have L0 : 0 ≤ L := div_nonneg hη den.le
  have balance : q * L + η = L := by
    have h : L * (1 - q) = η := div_mul_cancel₀ _ den.ne'
    linarith only [h]
  change dist (x (N + d) i) (z i) ≤ (q ^ d * A + L) * p i
  induction d generalizing i with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, one_mul] using (initial i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right L0) (hp i))
  | succ d ih =>
    have hC : 0 ≤ q ^ d * A + L := add_nonneg (mul_nonneg (pow_nonneg hq0 d) hA) L0
    have bound := inexact_step_bound T p z x e contract fixed error (N + d) hC ih i
    have allowance := tail (N + d) (Nat.le_add_right N d)
    calc
      _ ≤ (q * (q ^ d * A + L) + e (N + d)) * p i := bound
      _ ≤ (q * (q ^ d * A + L) + η) * p i :=
        mul_le_mul_of_nonneg_right (add_le_add (le_refl _) allowance) (hp i)
      _ = _ := by
        congr 1
        calc
          _ = q ^ (d + 1) * A + (q * L + η) := by rw [pow_succ]; ring
          _ = _ := by rw [balance]

/-- A tail error bound `η` gives an eventual weighted radius `η / (1 - q) + θ`
for any positive slack `θ`, with a single cutoff for all coordinates. -/
theorem eventually_dist_le_of_inexact_weighted_picard (T : (∀ i, X i) → (∀ i, X i))
    (p : ι → ℝ) (z : ∀ i, X i) (x : ℕ → ∀ i, X i) (e : ℕ → ℝ) {q K η θ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hp : ∀ i, 0 ≤ p i) (hK : 0 ≤ K)
    (he : ∀ n, 0 ≤ e n) (hη : 0 ≤ η) (hθ : 0 < θ)
    (contract : ContractsCoordinateBounds T p q) (fixed : T z = z)
    (initial : ∀ i, dist (x 0 i) (z i) ≤ K * p i)
    (error : ∀ n i, dist (x (n + 1) i) (T (x n) i) ≤ e n * p i)
    (tail : ∀ᶠ n in atTop, e n ≤ η) :
    ∀ᶠ n in atTop, ∀ i, dist (x n i) (z i) ≤ (η / (1 - q) + θ) * p i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp tail
  have finite (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, dist (x n i) (z i) ≤ A * p i := by
    induction n with
    | zero => exact ⟨K, hK, initial⟩
    | succ n ih =>
      obtain ⟨A, hA, hbound⟩ := ih
      exact ⟨q * A + e n, add_nonneg (mul_nonneg hq0 hA) (he n),
        inexact_step_bound T p z x e contract fixed error n hA hbound⟩
  obtain ⟨A, hA, bound⟩ := finite N
  have decay : Tendsto (fun d ↦ q ^ d * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const A
  obtain ⟨D, hD⟩ := Metric.tendsto_atTop.mp decay θ hθ
  apply eventually_atTop.mpr
  refine ⟨N + D, fun n hn i ↦ ?_⟩
  have hd : D ≤ n - N := by omega
  have close := hD (n - N) hd
  rw [Real.dist_eq, sub_zero] at close
  have window := dist_le_inexact_weighted_picard_restart T p z x e hq0 hq1 hp hA hη
    contract fixed error N bound hN (n - N) i
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at window
  refine window.trans (mul_le_mul_of_nonneg_right ?_ (hp i))
  have small := (le_abs_self _).trans close.le
  linarith only [small]

/-- Vanishing weighted step errors give convergence at every coordinate to the
supplied fixed state. The error allowances need not be summable. -/
theorem tendsto_of_inexact_weighted_picard (T : (∀ i, X i) → (∀ i, X i)) (p : ι → ℝ)
    (z : ∀ i, X i) (x : ℕ → ∀ i, X i) (e : ℕ → ℝ) {q K : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hp : ∀ i, 0 ≤ p i) (hK : 0 ≤ K) (he : ∀ n, 0 ≤ e n)
    (contract : ContractsCoordinateBounds T p q) (fixed : T z = z)
    (initial : ∀ i, dist (x 0 i) (z i) ≤ K * p i)
    (error : ∀ n i, dist (x (n + 1) i) (T (x n) i) ≤ e n * p i)
    (vanish : Tendsto e atTop (𝓝 0)) (i : ι) : Tendsto (fun n ↦ x n i) atTop (𝓝 (z i)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have den : 0 < p i + 1 := add_pos_of_nonneg_of_pos (hp i) zero_lt_one
  let θ := (ε / 4) / (p i + 1)
  let η := θ * (1 - q)
  have hθ : 0 < θ := div_pos (div_pos hε (by norm_num)) den
  have hη : 0 < η := mul_pos hθ (sub_pos.mpr hq1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp vanish η hη
  have tail : ∀ᶠ n in atTop, e n ≤ η := eventually_atTop.mpr ⟨N, fun n hn ↦ by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_dist_le_of_inexact_weighted_picard
    T p z x e hq0 hq1 hp hK he hη.le hθ contract fixed initial error tail)
  have scale : η / (1 - q) = θ := by
    dsimp only [η]
    rw [mul_div_assoc, div_self (sub_pos.mpr hq1).ne', mul_one]
  have budget : θ * p i ≤ ε / 4 := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) hθ.le).trans_eq (div_mul_cancel₀ _ den.ne')
  refine ⟨L, fun n hn ↦ ?_⟩
  have h := hL n hn i
  rw [scale, add_mul] at h
  linarith only [h, budget, hε]
