/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary protein counts of a self-regulating gene

The index in each row is the **total** number of proteins. In the bound row one of them
is protected from decay. The two master equations are imposed locally, not the moment
or cut balances that follow from them.

## References

Martin Jansen, *Stochastic equations for a self-regulating gene*, International Journal of
Biomathematics 10 (2017), 1750046, doi:10.1142/S1793524517500462. Equation numbers refer
to arXiv:1403.3265v1.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace SelfRegulatingGene

/-- A stationary distribution of the two-state gene: `u n` and `b n` are nonnegative joint
masses of total count `n` with unbound and bound promoter, of respective sums `p` and `1-p`.
The bound row has zero mass at zero. The unbound and bound production rates are `l > 0` and
`t ≥ 0`, binding and release rates are `ψ, θ > 0`, and free protein decays at rate `μ > 0`.
Each state's incoming rate equals its outgoing rate under the five mass-action reactions.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, master equation (2.1). -/
structure Stationary (l t ψ θ μ p : ℝ) (u b : ℕ → ℝ) : Prop where
  /-- The unbound production, binding, release and degradation rates are positive;
  bound production is nonnegative.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1. -/
  rates : 0 < l ∧ 0 ≤ t ∧ 0 < ψ ∧ 0 < θ ∧ 0 < μ
  /-- Both joint masses at every natural total count are nonnegative.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, definition of `X`. -/
  nonneg (n : ℕ) : 0 ≤ u n ∧ 0 ≤ b n
  /-- The unbound and bound rows have sums `p` and `1-p`, respectively.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, definition of `X`. -/
  mass : HasSum u p ∧ HasSum b (1 - p)
  /-- With a bound promoter there is at least one protein: `b 0 = 0`.

Sources: Martin Jansen, arXiv:1403.3265v1, §2.1, immediately before (2.1). -/
  bound_zero : b 0 = 0
  /-- Stationarity at zero unbound: production out equals degradation in.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1) at zero. -/
  unbound_zero : l * u 0 = μ * u 1
  /-- At positive total count `n+1` in the unbound row, production, binding and free decay
  out balance production from `n`, decay from `n+2`, and release from the bound row.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1). -/
  unbound_succ (n : ℕ) : (l + (ψ + μ) * (n + 1 : ℝ)) * u (n + 1) =
    l * u n + μ * (n + 2 : ℝ) * u (n + 2) + θ * b (n + 1)
  /-- At positive total count `n+1` in the bound row, production, release and decay of
  `n` free proteins out balance production from `n`, decay from `n+2`, and binding.

Sources: Martin Jansen, arXiv:1403.3265v1, master equation (2.1). -/
  bound_succ (n : ℕ) : (t + θ + μ * n) * b (n + 1) =
    t * b n + μ * (n + 1 : ℝ) * b (n + 2) + ψ * (n + 1 : ℝ) * u (n + 1)

variable {l t ψ θ μ p : ℝ} {u b : ℕ → ℝ}

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the production flux
from total count `n` to `n+1` equals the decay flux back, for every `n ≥ 0`. Only `n` of the
`n+1` bound-row proteins are free to decay.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 1, (2.2). -/
theorem level_balance (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    μ * (n + 1 : ℝ) * u (n + 1) + μ * n * b (n + 1) = l * u n + t * b n := by
  induction n with
  | zero => simpa [h.bound_zero] using h.unbound_zero.symm
  | succ n ih =>
    push_cast
    linarith only [h.unbound_succ n, h.bound_succ n, ih]

private noncomputable def current (l μ : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  l * u n - μ * (n + 1 : ℝ) * u (n + 1)

private theorem current_zero (h : Stationary l t ψ θ μ p u b) : current l μ u 0 = 0 := by
  simpa [current] using sub_eq_zero.mpr h.unbound_zero

private theorem current_bound (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    current l μ u n = μ * n * b (n + 1) - t * b n := by
  unfold current
  linarith only [level_balance h n]

private theorem current_step (h : Stationary l t ψ θ μ p u b) (n : ℕ) :
    current l μ u (n + 1) - current l μ u n = θ * b (n + 1) - ψ * (n + 1 : ℝ) * u (n + 1) := by
  unfold current
  push_cast
  linarith only [h.unbound_succ n]

private lemma shifted {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (hz : f 0 = 0) :
    HasSum (fun n => f (n + 1)) a := by
  simpa [hz] using (hasSum_nat_add_iff' (f := f) 1).2 hf

private lemma row_summable (h : Stationary l t ψ θ μ p u b) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * (u n + b n)) := by
  obtain ⟨hl, ht, _, _, hm⟩ := h.rates
  induction k with
  | zero => simpa using (h.mass.1.add h.mass.2).summable
  | succ k ih =>
    apply (summable_nat_add_iff 2).1
    have hprev := (summable_nat_add_iff 1).2 ih
    let C := max l t
    have hc : 0 ≤ C := le_trans hl.le (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (add_nonneg (h.nonneg _).1 (h.nonneg _).2)) (fun n => ?_)
      (hprev.mul_left ((2 : ℝ) ^ (k + 1) * C / μ))
    have cut := level_balance h (n + 1)
    push_cast at cut ⊢
    have hb := h.nonneg (n + 2)
    have hx : μ * ((n : ℝ) + 1) * (u (n + 2) + b (n + 2)) ≤ C * (u (n + 1) + b (n + 1)) := by
      nlinarith only [cut, mul_nonneg hm.le hb.1,
        mul_nonneg (sub_nonneg.mpr (le_max_left l t)) (h.nonneg (n + 1)).1,
        mul_nonneg (sub_nonneg.mpr (le_max_right l t)) (h.nonneg (n + 1)).2,
        show C = max l t from rfl]
    have hp : ((n : ℝ) + 2) ^ (k + 1) ≤ (2 * ((n : ℝ) + 1)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
    rw [mul_pow, pow_succ ((n : ℝ) + 1)] at hp
    calc
      _ ≤ (2 ^ (k + 1) * (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1))) * (u (n + 2) + b (n + 2)) :=
        mul_le_mul_of_nonneg_right hp (add_nonneg hb.1 hb.2)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm]
        convert mul_le_mul_of_nonneg_left hx (show 0 ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) + 1) ^ k
          by positivity) using 1 <;> ring

private theorem moments_summable (h : Stationary l t ψ θ μ p u b) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * u n) ∧ Summable (fun n : ℕ => (n : ℝ) ^ k * b n) := by
  constructor <;> apply Summable.of_nonneg_of_le _ _ (row_summable h k)
  · exact fun n => mul_nonneg (by positivity) (h.nonneg n).1
  · exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h.nonneg n).2) (by positivity)
  · exact fun n => mul_nonneg (by positivity) (h.nonneg n).2
  · exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.nonneg n).1) (by positivity)

private lemma first_u (h : Stationary l t ψ θ μ p u b) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * u (n + 1)) (∑' n : ℕ, (n : ℝ) * u n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * u n) := by simpa using (moments_summable h 1).1
  simpa only [Nat.cast_add, Nat.cast_one] using shifted hs.hasSum (by simp)

private lemma first_b (h : Stationary l t ψ θ μ p u b) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * b (n + 1)) (∑' n : ℕ, (n : ℝ) * b n) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) * b n) := by simpa using (moments_summable h 1).2
  simpa only [Nat.cast_add, Nat.cast_one] using shifted hs.hasSum (by simp)

private lemma sum_current (h : Stationary l t ψ θ μ p u b) :
    HasSum (current l μ u) (l * p - μ * ∑' n : ℕ, (n : ℝ) * u n) := by
  simpa [current, mul_assoc] using (h.mass.1.mul_left l).sub ((first_u h).mul_left μ)

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the release flux
`θ (1-p)` equals the binding flux `ψ E[N 1_U]`, with `N` the total count and `p = P(U)`.

Sources: Martin Jansen, arXiv:1403.3265v1, Theorem 1, equation (2.3). -/
theorem switching_balance (h : Stationary l t ψ θ μ p u b) :
    θ * (1 - p) = ψ * ∑' n : ℕ, (n : ℝ) * u n := by
  have hs := sum_current h
  have hz : HasSum (fun n => current l μ u (n + 1) - current l μ u n) 0 := by
    simpa using (shifted hs (current_zero h)).sub hs
  have hsw := ((shifted h.mass.2 h.bound_zero).mul_left θ).sub ((first_u h).mul_left ψ)
  have eqs := (hz.congr_fun (fun n => (current_step h n).trans (by ring))).unique hsw
  linarith

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the mean total count
is `(1-p)(1+t/μ) + p l/μ`, and its unbound contribution is `(1-p)θ/ψ`, where `p = P(U)`.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.1, equations (2.6) and (2.7). -/
theorem first_moments (h : Stationary l t ψ θ μ p u b) :
    (∑' n : ℕ, (n : ℝ) * (u n + b n)) = (1 - p) * (1 + t / μ) + p * (l / μ) ∧
    (∑' n : ℕ, (n : ℝ) * u n) = (1 - p) * θ / ψ := by
  obtain ⟨_, _, hψ, _, hm⟩ := h.rates
  have hu := first_u h
  have hb := first_b h
  have hx := (hu.add (hb.sub (shifted h.mass.2 h.bound_zero))).mul_left μ
  have heq := (hx.congr_fun (fun n => show _ = l * u n + t * b n by
    linarith only [level_balance h n])).unique ((h.mass.1.mul_left l).add (h.mass.2.mul_left t))
  have su := (moments_summable h 1).1
  have sb := (moments_summable h 1).2
  simp only [pow_one] at su sb
  constructor
  · simp_rw [mul_add]
    rw [su.tsum_add sb]
    field_simp [hm.ne']
    linarith only [heq]
  · exact (eq_div_iff hψ.ne').2 (by linarith only [switching_balance h])

/-- In a normalized stationary law with `l, ψ, θ, μ > 0` and `t ≥ 0`, the mean total count
lies between `min(l,t+μ)/μ` and `max(l,t+μ)/μ`.

Sources: Martin Jansen, arXiv:1403.3265v1, Corollary 2.1, equation (2.10). -/
theorem mean_bounds (h : Stationary l t ψ θ μ p u b) :
    min l (t + μ) / μ ≤ (∑' n : ℕ, (n : ℝ) * (u n + b n)) ∧
      (∑' n : ℕ, (n : ℝ) * (u n + b n)) ≤ max l (t + μ) / μ := by
  have hp : 0 ≤ p := h.mass.1.tsum_eq ▸ tsum_nonneg (fun n => (h.nonneg n).1)
  have hb : 0 ≤ 1 - p := h.mass.2.tsum_eq ▸ tsum_nonneg (fun n => (h.nonneg n).2)
  have hm := h.rates.2.2.2.2
  rw [(first_moments h).1]
  constructor
  · field_simp [hm.ne']
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (min_le_left l (t + μ))),
      mul_nonneg hb (sub_nonneg.mpr (min_le_right l (t + μ)))]
  · field_simp [hm.ne']
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (le_max_left l (t + μ))),
      mul_nonneg hb (sub_nonneg.mpr (le_max_right l (t + μ)))]

end SelfRegulatingGene
