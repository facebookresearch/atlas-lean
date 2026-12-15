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
# Positive linear recurrences with uniformly vanishing input

A bounded unit response supplies moving weights for a positive linear recurrence.
In those weights, the transient decays geometrically and the forcing contributes
at most a constant times its tail ceiling. Applying the same estimate to both
signs works for signed states and inputs, uniformly over the index type.
-/

public section

open Filter Topology

variable {ι : Type*}

private theorem nonneg_maps_monotone
    (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hA : ∀ u, 0 ≤ u → 0 ≤ A u) : Monotone A := by
  intro u v huv i
  have h : 0 ≤ v - u := fun j ↦ sub_nonneg.mpr (huv j)
  simpa only [map_sub, Pi.zero_apply, Pi.sub_apply, sub_nonneg] using hA (v - u) h i

private theorem le_weighted_response_with_ceiling
    (A : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (r z : ℕ → ι → ℝ)
    (hA : ∀ k u, 0 ≤ u → 0 ≤ A k u) {M b ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (rstep : ∀ k, r (k + 1) = A k (r k) + (fun _ ↦ 1))
    (weighted : ∀ k, A k (r k) ≤ ρ • r (k + 1)) (N : ℕ)
    (step : ∀ k ≥ N, z (k + 1) ≤ A k (z k) + (fun _ ↦ b))
    (initial : z N ≤ (M + b) • r N) (n : ℕ) :
    z (N + n) ≤ (M * ρ ^ n + b) • r (N + n) := by
  induction n with
  | zero => simpa only [Nat.add_zero, pow_zero, mul_one] using initial
  | succ n ih =>
    rw [Nat.add_succ]
    calc
      z (N + n + 1) ≤ A (N + n) (z (N + n)) + (fun _ ↦ b) :=
        step _ (Nat.le_add_right _ _)
      _ ≤ A (N + n) ((M * ρ ^ n + b) • r (N + n)) + (fun _ ↦ b) := by
        intro i
        exact add_le_add (nonneg_maps_monotone _ (hA (N + n)) ih i) (le_refl b)
      _ = (M * ρ ^ n + b) • A (N + n) (r (N + n)) + (fun _ ↦ b) := by rw [map_smul]
      _ ≤ (M * ρ ^ (n + 1) + b) • r (N + n + 1) := by
        intro i
        have h := congrFun (rstep (N + n)) i
        change r (N + n + 1) i = A (N + n) (r (N + n)) i + 1 at h
        have w : A (N + n) (r (N + n)) i ≤ ρ * r (N + n + 1) i := weighted _ i
        change (M * ρ ^ n + b) * A (N + n) (r (N + n)) i + b ≤
          (M * ρ ^ (n + 1) + b) * r (N + n + 1) i
        rw [pow_succ]
        calc
          _ = (M * ρ ^ n) * A (N + n) (r (N + n)) i +
              b * (A (N + n) (r (N + n)) i + 1) := by ring
          _ ≤ (M * ρ ^ n) * (ρ * r (N + n + 1) i) + b * r (N + n + 1) i := by
            rw [← h]
            exact add_le_add (mul_le_mul_of_nonneg_left w (mul_nonneg hM (pow_nonneg hρ n)))
              (le_refl _)
          _ = _ := by ring

/-- A finite bound for a positive linear recurrence with signed additive inputs.
From a positive restart the initial bound fades geometrically; a uniform input
ceiling `b` contributes at most `b * C` where `C` bounds the zero-initial unit response. -/
theorem abs_le_geometric_add_ceiling_of_positive_unit_response
    (A : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (r x e : ℕ → ι → ℝ)
    (hA : ∀ k u, 0 ≤ u → 0 ≤ A k u) (rzero : r 0 = 0)
    (rstep : ∀ k, r (k + 1) = A k (r k) + (fun _ ↦ 1))
    (xstep : ∀ k, x (k + 1) = A k (x k) + e k) {C M b : ℝ}
    (hC : 1 ≤ C) (hM : 0 ≤ M) (hb : 0 ≤ b) (bounded : ∀ k i, r k i ≤ C)
    (N : ℕ) (hN : 0 < N) (initial : ∀ i, |x N i| ≤ M)
    (ceiling : ∀ k ≥ N, ∀ i, |e k i| ≤ b) (n : ℕ) (i : ι) :
    |x (N + n) i| ≤ (M * (1 - 1 / C) ^ n + b) * C := by
  let ρ : ℝ := 1 - 1 / C
  have Cpos : 0 < C := zero_lt_one.trans_le hC
  have ρ0 : 0 ≤ ρ := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hC)
  have r0 (k : ℕ) : 0 ≤ r k := by
    induction k with
    | zero => rw [rzero]
    | succ k ih =>
      rw [rstep k]
      intro j
      change 0 ≤ A k (r k) j + 1
      exact add_nonneg (hA k _ ih j) zero_le_one
  have rOne (j : ι) : 1 ≤ r N j := by
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hN).elim
    | succ k =>
      rw [rstep k]
      change 1 ≤ A k (r k) j + 1
      exact le_add_of_nonneg_left (hA k _ (r0 k) j)
  have weighted (k : ℕ) : A k (r k) ≤ ρ • r (k + 1) := by
    intro j
    have hdiv : r (k + 1) j / C ≤ 1 := (div_le_iff₀ Cpos).mpr (by
      simpa only [one_mul] using bounded (k + 1) j)
    have h := congrFun (rstep k) j
    change r (k + 1) j = A k (r k) j + 1 at h
    change A k (r k) j ≤ (1 - 1 / C) * r (k + 1) j
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith
  have start (j : ι) : M ≤ ((M + b) • r N) j := calc
    M ≤ M + b := le_add_of_nonneg_right hb
    _ = (M + b) * 1 := (mul_one _).symm
    _ ≤ (M + b) * r N j := mul_le_mul_of_nonneg_left (rOne j) (add_nonneg hM hb)
  have posStep (k : ℕ) (hk : N ≤ k) : x (k + 1) ≤ A k (x k) + (fun _ ↦ b) := by
    rw [xstep k]
    intro j
    exact add_le_add (le_refl _) (abs_le.mp (ceiling k hk j)).2
  have negStep (k : ℕ) (hk : N ≤ k) : -x (k + 1) ≤ A k (-x k) + (fun _ ↦ b) := by
    rw [xstep k, neg_add, (A k).map_neg]
    intro j
    exact add_le_add (le_refl _) (neg_le.mp (abs_le.mp (ceiling k hk j)).1)
  have up := le_weighted_response_with_ceiling A r x hA hM ρ0 rstep weighted N posStep
    (fun j ↦ (abs_le.mp (initial j)).2.trans (start j)) n i
  have down := le_weighted_response_with_ceiling A r (fun k ↦ -x k) hA hM ρ0 rstep weighted N
    negStep (fun j ↦ (neg_le.mp (abs_le.mp (initial j)).1).trans (start j)) n i
  have bound : ((M * ρ ^ n + b) • r (N + n)) i ≤ (M * ρ ^ n + b) * C :=
    mul_le_mul_of_nonneg_left (bounded (N + n) i)
      (add_nonneg (mul_nonneg hM (pow_nonneg ρ0 n)) hb)
  exact abs_le.mpr ⟨neg_le.mp (down.trans bound), up.trans bound⟩

/-- A bounded unit response makes uniformly vanishing inputs give uniformly
vanishing states, provided each positive-time state is bounded over the coordinates. -/
theorem uniformly_tendsto_zero_of_positive_unit_response
    (A : ℕ → ((ι → ℝ) →ₗ[ℝ] (ι → ℝ))) (r x e : ℕ → ι → ℝ)
    (hA : ∀ k u, 0 ≤ u → 0 ≤ A k u) (rzero : r 0 = 0)
    (rstep : ∀ k, r (k + 1) = A k (r k) + (fun _ ↦ 1))
    (xstep : ∀ k, x (k + 1) = A k (x k) + e k) {C : ℝ}
    (hC : 1 ≤ C) (bounded : ∀ k i, r k i ≤ C)
    (stateBound : ∀ N, 0 < N → ∃ M : ℝ, 0 ≤ M ∧ ∀ i, |x N i| ≤ M)
    (vanish : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ i, |e k i| < ε) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ i, |x k i| < ε := by
  intro ε hε
  have Cpos : 0 < C := zero_lt_one.trans_le hC
  have denom : 0 < C + 1 := by linarith
  let b := ε / 2 / (C + 1)
  have hb : 0 < b := div_pos (half_pos hε) denom
  have spend : b * C ≤ ε / 2 := calc
    b * C ≤ b * (C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hb.le
    _ = ε / 2 := div_mul_cancel₀ _ denom.ne'
  obtain ⟨N₀, small⟩ := vanish b hb
  let N := max N₀ 1
  have hN : 0 < N := (Nat.succ_pos 0).trans_le (le_max_right _ _)
  obtain ⟨M, hM, initial⟩ := stateBound N hN
  have ceiling (k : ℕ) (hk : N ≤ k) (i : ι) : |e k i| ≤ b :=
    (small k ((le_max_left N₀ 1).trans hk) i).le
  let ρ : ℝ := 1 - 1 / C
  have ρ0 : 0 ≤ ρ := sub_nonneg.mpr (by
    simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) hC)
  have ρlt : ρ < 1 := sub_lt_self _ (one_div_pos.mpr Cpos)
  have limit : Tendsto (fun n ↦ (M * ρ ^ n) * C) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρlt).const_mul M).mul_const C
  obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp limit (ε / 2) (half_pos hε)
  refine ⟨N + L, fun k hk i ↦ ?_⟩
  have Nk : N ≤ k := (Nat.le_add_right N L).trans hk
  have Lk : L ≤ k - N := Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hk)
  have h := abs_le_geometric_add_ceiling_of_positive_unit_response A r x e hA rzero rstep
    xstep hC hM hb.le bounded N hN initial ceiling (k - N) i
  rw [Nat.add_sub_of_le Nk] at h
  change |x k i| ≤ (M * ρ ^ (k - N) + b) * C at h
  have near := hL (k - N) Lk
  rw [Real.dist_eq, sub_zero] at near
  have first := (le_abs_self _).trans_lt near
  linarith only [h, first, spend]
