/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A moving input spike need not give a pointwise vanishing response

At time `k`, a positive linear map reads coordinate `k`, scales it by `ρ`,
and sends that value to every coordinate. An input spike at coordinate `k+1`
then disappears from each fixed input coordinate, but the next map sees it.
Even with a uniform coordinate contraction factor `0 < ρ < 1` and bounded
zero-initial responses, the forced state does not tend to zero at any coordinate.
-/

public section

open Filter Topology

private noncomputable def readCoordinate (ρ : ℝ) (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun u _ := ρ * u k
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def spike (k i : ℕ) : ℝ := if i = k + 1 then 1 else 0

private theorem spike_range (k i : ℕ) : 0 ≤ spike k i ∧ spike k i ≤ 1 := by
  by_cases h : i = k + 1 <;> simp [spike, h]

private noncomputable def response (ρ : ℝ) (e : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | k + 1 => readCoordinate ρ k (response ρ e k) + e k

private theorem response_range {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (e : ℕ → ℕ → ℝ)
    (he : ∀ k i, 0 ≤ e k i ∧ e k i ≤ 1) (k i : ℕ) :
    0 ≤ response ρ e k i ∧ response ρ e k i ≤ 1 / (1 - ρ) := by
  have pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have stable : ρ * (1 / (1 - ρ)) + 1 = 1 / (1 - ρ) := by
    have h := div_mul_cancel₀ (1 : ℝ) pos.ne'
    nlinarith [h]
  induction k generalizing i with
  | zero =>
    change 0 ≤ (0 : ℝ) ∧ 0 ≤ 1 / (1 - ρ)
    exact ⟨le_rfl, div_nonneg zero_le_one pos.le⟩
  | succ k ih =>
    change 0 ≤ ρ * response ρ e k k + e k i ∧
      ρ * response ρ e k k + e k i ≤ 1 / (1 - ρ)
    refine ⟨add_nonneg (mul_nonneg hρ0 (ih k).1) (he k i).1, ?_⟩
    calc
      _ ≤ ρ * (1 / (1 - ρ)) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih k).2 hρ0) (he k i).2
      _ = _ := stable

/-- A uniformly contracting positive recurrence can fail to fade even pointwise
under pointwise vanishing inputs. Both its unit and forced responses are bounded
by `1/(1-ρ)`; the forced response is at least `ρ` everywhere from time two onward. -/
theorem exists_pointwise_vanishing_input_with_nonvanishing_response
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (A : ℕ → ((ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))) (e r x : ℕ → ℕ → ℝ),
      (∀ k u, 0 ≤ u → 0 ≤ A k u) ∧
      (∀ (k : ℕ) (u : ℕ → ℝ) (M : ℝ), (∀ i, |u i| ≤ M) → ∀ i, |A k u i| ≤ ρ * M) ∧
      (∀ k i, 0 ≤ e k i ∧ e k i ≤ 1) ∧
      (∀ i, Tendsto (fun k ↦ e k i) atTop (𝓝 0)) ∧
      r 0 = 0 ∧ (∀ k, r (k + 1) = A k (r k) + (fun _ ↦ 1)) ∧
      (∀ k i, 0 ≤ r k i ∧ r k i ≤ 1 / (1 - ρ)) ∧
      x 0 = 0 ∧ (∀ k, x (k + 1) = A k (x k) + e k) ∧
      (∀ k i, 0 ≤ x k i ∧ x k i ≤ 1 / (1 - ρ)) ∧ ∀ k i, ρ ≤ x (k + 2) i := by
  let r := response ρ (fun _ _ ↦ 1)
  let x := response ρ spike
  have xb := response_range hρ0.le hρ1 spike spike_range
  refine ⟨readCoordinate ρ, spike, r, x, ?_, ?_, spike_range, ?_, rfl, fun _ ↦ rfl,
    response_range hρ0.le hρ1 (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩),
    rfl, fun _ ↦ rfl, xb, ?_⟩
  · intro k u hu i
    change 0 ≤ ρ * u k
    exact mul_nonneg hρ0.le (hu k)
  · intro k u M hu i
    change |ρ * u k| ≤ ρ * M
    rw [abs_mul, abs_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left (hu k) hρ0.le
  · intro i
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    refine ⟨i, fun k hk ↦ ?_⟩
    have h : i ≠ k + 1 := by omega
    simpa [spike, h] using hε
  · intro k i
    have first : 1 ≤ x (k + 1) (k + 1) := by
      change 1 ≤ ρ * x k k + spike k (k + 1)
      simp only [spike]
      exact le_add_of_nonneg_left (mul_nonneg hρ0.le (xb k k).1)
    change ρ ≤ ρ * x (k + 1) (k + 1) + spike (k + 1) i
    have step := mul_le_mul_of_nonneg_left first hρ0.le
    simpa only [mul_one] using step.trans
      (le_add_of_nonneg_right (spike_range (k + 1) i).1)
