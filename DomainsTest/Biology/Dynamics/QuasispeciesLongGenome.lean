/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesLongGenome
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for the long-genome limit of Eigen's quasispecies model: the class mutation matrix of a
binary alphabet with one site, the model without mutation, uniqueness of the stationary point
with mutation, stationary states of the infinite system for a single-peak fitness (an index in
`I(f)`, an index outside it, and a fitness with no stationary state), the deterministic Moran
fixed points, and the error threshold in a concrete regime. -/

open Filter Topology

namespace DomainsTest.Biology.Dynamics.QuasispeciesLongGenome

open Domains.Biology.Dynamics.QuasispeciesLongGenome

/-- For a binary alphabet and one site, `M = [[1 - q, q], [q, 1 - q]]`. -/
example (q : ℝ) : mutationMatrix 2 1 q = !![1 - q, q; q, 1 - q] := by
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [mutationMatrix, Finset.sum_range_succ]

/-- Without mutation every vertex of the simplex is stationary (`κ = 4`, `ℓ = 3`, class `2`). -/
example (f : Fin 4 → ℝ) : eigenField f (mutationMatrix 4 3 0) (Pi.single 2 1) = 0 :=
  (eigen_q_zero 4 3 f).2.1 2

/-- Without mutation and with `ℓ = 1`, the stationary point in the simplex is not unique. -/
example (f : Fin 2 → ℝ) : ¬ ∃! x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
    eigenField f (mutationMatrix 2 1 0) x = 0 :=
  (eigen_q_zero 2 1 f).2.2.1 le_rfl

/-- With mutation (`q = 1/2`, `κ = 2`, `ℓ = 1`, `f = (2, 1)`) the stationary point is unique,
positive, and attracts every solution started in the simplex. -/
example : ∃ xs : Fin 2 → ℝ, (∀ i, 0 < xs i) ∧
    (∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      eigenField ![2, 1] (mutationMatrix 2 1 (1 / 2)) y = 0 → y = xs) ∧
    ∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (eigenField ![2, 1] (mutationMatrix 2 1 (1 / 2)) (x t)) t) →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs) := by
  obtain ⟨-, xs, -, huniq, hpos, -, -, -, hconv⟩ := eigen_finite_model (κ := 2) (ℓ := 1)
    (q := 1 / 2) le_rfl (by norm_num) (by norm_num) (f := ![2, 1])
    (by intro i; fin_cases i <;> norm_num)
  exact ⟨xs, hpos, huniq, hconv⟩

/-- The single-peak fitness `c, 1, 1, …`. -/
private noncomputable def peak (c : ℝ) (k : ℕ) : ℝ := if k = 0 then c else 1

private theorem peak_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < peak c k := by
  unfold peak
  split_ifs
  · exact hc
  · exact one_pos

private theorem peak_tendsto (c : ℝ) : Tendsto (peak c) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk => by
    simp [peak, Nat.one_le_iff_ne_zero.1 hk]⟩)

private theorem peak_max {c : ℝ} (hc : 1 < c) (k : ℕ) (hk : 0 < k) : peak c k < peak c 0 := by
  simp [peak, hk.ne', hc]

/-- For the single peak `4, 1, 1, …` and `a = 1`, the class `0` is in `I(f)`... -/
example : 0 ∈ recordSet (peak 4) 1 := by
  refine ⟨?_, fun j hj => peak_max (by norm_num) j hj⟩
  have h := Real.exp_one_lt_d9
  rw [show peak 4 0 = 4 from ite_eq_left rfl, Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
  linarith

/-- ... and the class `1` is not: `f(1) e^{-1} = e^{-1} < 1`. -/
example : 1 ∉ recordSet (peak 4) 1 := by
  rintro ⟨h, -⟩
  have h1 : peak 4 1 = 1 := ite_eq_right one_ne_zero
  rw [h1, one_mul] at h
  exact absurd h (not_lt.2 (Real.exp_le_one_iff.2 (by norm_num)))

/-- Hence the infinite system has exactly one stationary probability vector with `ρ₀ > 0`, and it
is a fixed point of the infinite deterministic Moran map. -/
example : ∃! ρ : ℕ → ℝ, IsStationaryProb (peak 4) 1 ρ ∧ (∀ k < 0, ρ k = 0) ∧ 0 < ρ 0 := by
  refine existsUnique_isStationaryProb zero_le_one (peak_pos (by norm_num)) (peak_tendsto 4)
    ⟨?_, fun j hj => peak_max (by norm_num) j hj⟩
  have h := Real.exp_one_lt_d9
  rw [show peak 4 0 = 4 from ite_eq_left rfl, Real.exp_neg, ← div_eq_mul_inv,
    one_lt_div (Real.exp_pos 1)]
  linarith

example {ρ : ℕ → ℝ} (hρ : IsStationaryProb (peak 4) 1 ρ) (k : ℕ) :
    ρ k = (∑ i ∈ Finset.range (k + 1), ρ i * peak 4 i *
      (Real.exp (-1) * 1 ^ (k - i) / (k - i).factorial)) / ∑' i, ρ i * peak 4 i :=
  (moran_fixed_iff_isStationaryProb (peak_pos (by norm_num)) (peak_tendsto 4) hρ.1 hρ.2.1).2
    hρ k

/-- Below the threshold (`f(0) e^{-1} = 2/e < 1` for the peak `2, 1, 1, …`) there is no
stationary probability vector at all: its leading index `i` would need `f(i) e^{-1} ≥ 1`. -/
example : ¬ ∃ ρ : ℕ → ℝ, IsStationaryProb (peak 2) 1 ρ := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨i, -, -, -, -, hge, -⟩ :=
    isStationaryProb_leading one_pos (peak_pos (by norm_num)) (peak_tendsto 2) hρ
  have hle : peak 2 i ≤ 2 := by unfold peak; split_ifs <;> norm_num
  have he := Real.exp_one_gt_d9
  have h2 : peak 2 i * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    linarith
  linarith

/-- The error threshold in the regime `ℓₙ = n + 1`, `qₙ = 1 / (2 (n + 1))` (so `ℓₙ qₙ = 1/2`) for
the single peak `4, 1, 1, …`, above the threshold (`4 e^{-1/2} > 1`): the stationary points
converge coordinatewise to the stationary state with `ρ₀ > 0`. -/
example {xs : ∀ n : ℕ, Fin (n + 1 + 1) → ℝ} (hxs0 : ∀ n i, 0 ≤ xs n i)
    (hxs1 : ∀ n, ∑ i, xs n i = 1)
    (hxs : ∀ n : ℕ, eigenField (fun i => peak 4 i)
      (mutationMatrix 2 (n + 1) (1 / (2 * ((n : ℝ) + 1)))) (xs n) = 0) :
    ∃ ρ : ℕ → ℝ, IsStationaryProb (peak 4) (1 / 2) ρ ∧ 0 < ρ 0 ∧ ∀ k,
      Tendsto (fun n : ℕ => if h : k < n + 1 + 1 then xs n ⟨k, h⟩ else 0) atTop (𝓝 (ρ k)) := by
  have hq : ∀ n : ℕ, 0 < 1 / (2 * ((n : ℝ) + 1)) ∧ 1 / (2 * ((n : ℝ) + 1)) < 1 := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  refine (tendsto_eigen_stationary (κ := 2) le_rfl (a := 1 / 2) (by norm_num)
    (peak_pos (by norm_num)) (peak_max (by norm_num)) (peak_tendsto 4) (ℓ := fun n => n + 1)
    (q := fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) hq (tendsto_add_atTop_nat 1) ?_ ?_ hxs0 hxs1
    hxs).2 ?_
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    field_simp
  · refine tendsto_const_nhds.congr fun n => ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    push_cast
    field_simp
  · have h := Real.exp_one_lt_d9
    have h2 : Real.exp (1 / 2) < 4 := by
      have : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      linarith
    rw [show peak 4 0 = 4 from ite_eq_left rfl, Real.exp_neg, ← div_eq_mul_inv,
      one_lt_div (Real.exp_pos _)]
    exact h2

/-- In the same regime, uniform convergence of the trajectories of Eigen's system gives
convergence at every fixed time `t ∈ [0, T]`, for the single peak `4, 1, 1, …` and `a = 1/2`. -/
example {x : ∀ n : ℕ, ℝ → Fin (n + 1 + 1) → ℝ}
    (hx : ∀ (n : ℕ) t, 0 ≤ t → HasDerivAt (x n) (eigenField (fun i => peak 4 i)
      (mutationMatrix 2 (n + 1) (1 / (2 * ((n : ℝ) + 1)))) (x n t)) t)
    (hx0 : ∀ n i, 0 ≤ x n 0 i) (hx1 : ∀ n, ∑ i, x n 0 i = 1) {y : ℝ → lp (fun _ : ℕ => ℝ) 1}
    (hy : IsInfiniteSolution (peak 4) (1 / 2) y) (hy0 : ∀ k, 0 ≤ y 0 k)
    (hy1 : ∑' k, y 0 k = 1)
    (hinit : ∀ k, Tendsto (fun n : ℕ => if h : k < n + 1 + 1 then x n 0 ⟨k, h⟩ else 0) atTop
      (𝓝 (y 0 k))) (k : ℕ) {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun n : ℕ => if h : k < n + 1 + 1 then x n t ⟨k, h⟩ else 0) atTop (𝓝 (y t k)) := by
  have hq : ∀ n : ℕ, 0 < 1 / (2 * ((n : ℝ) + 1)) ∧ 1 / (2 * ((n : ℝ) + 1)) < 1 := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have hq0 : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    field_simp
  have hℓq : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) * (1 / (2 * ((n : ℝ) + 1)))) atTop
      (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    push_cast
    field_simp
  exact (tendstoUniformlyOn_eigen_trajectory (κ := 2) le_rfl (by norm_num)
    (peak_pos (by norm_num)) (peak_tendsto 4) (ℓ := fun n => n + 1) hq
    (tendsto_add_atTop_nat 1) hq0 hℓq hx hx0 hx1 hy hy0 hy1 hinit k T).tendsto_at ht

/-- For the infinite system, solutions started at probability vectors stay probability vectors. -/
example {y : ℝ → lp (fun _ : ℕ => ℝ) 1} (hy : IsInfiniteSolution (peak 4) 1 y)
    (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : ∑' k, y 0 k = 1) : ∑' k, y 2 k = 1 :=
  (isInfiniteSolution_mem_E zero_le_one (peak_pos (by norm_num)) (peak_tendsto 4) hy hy0 hy1
    zero_le_two).2

/-- Solutions of the infinite system exist: a stationary probability vector, as an element of
`ℓ¹`, gives a constant solution. -/
example {f : ℕ → ℝ} {a : ℝ} {z : lp (fun _ : ℕ => ℝ) 1} (hz : IsStationaryProb f a z) :
    IsInfiniteSolution f a fun _ => z := fun t _ =>
  ⟨0, hasDerivAt_const t z, by
    funext k
    simp [hz.2.2 k]⟩

end DomainsTest.Biology.Dynamics.QuasispeciesLongGenome
