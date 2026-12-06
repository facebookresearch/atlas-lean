/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.BevertonHoltCushingHenson
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all Domains.Biology.Ecology.BevertonHoltCushingHenson
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The periodic Beverton–Holt solution has average below the average carrying capacity

For inherent growth `ν > 1` and positive carrying capacities `K_t` of period `p > 0`, a positive
solution of the Beverton–Holt recurrence `x_{t+1} = ν K_t x_t / (K_t + (ν - 1) x_t)` that is
`p`-periodic has average over a period at most the average of `K` over a period, with strict
inequality when `K` is not constant: a periodic environment is deleterious (the second
Cushing–Henson conjecture).

## Main results

* `periodic_average_lt`: the averaged inequality and its strict form.

## Implementation notes

The proof is Stević's. With `y_t = 1 / x_t` and `a = 1 / ν`, the recurrence becomes the affine
recurrence `y_{t+1} = a y_t + (1 - a) / K_t`. Iterating it `p` times and using `y_{t+p} = y_t`
gives `y_t = Σ_{k < p} c_k / K_{t+k}` with the weights `c_k = (1 - a) a^{p-1-k} / (1 - a^p) > 0`,
which sum to `1`. Jensen's inequality for the strictly convex function `z ↦ 1/z` on `(0, ∞)`
gives `x_t = 1 / y_t ≤ Σ_{k < p} c_k K_{t+k}`, strictly when the `K_{t+k}`, `k < p`, are not all
equal, which for a nonconstant `p`-periodic `K` is the case. Summing over `t < p`, periodicity of
`K` turns `Σ_t Σ_k c_k K_{t+k}` into `Σ_t K_t`. Stević's weights `α_j = (ν - 1) ν^j / (ν^p - 1)`
(his equation (1.7)), on `K_{t+j}` with the index taken modulo `p`, are these `c_j`.

Stević states Theorem 1.3 for `p ≥ 2` and a nonconstant `K`, with the strict inequality; the
statement here also covers `p = 1` and constant `K`, with the non-strict inequality.

## References

* S. Stević, *A short proof of the Cushing–Henson conjecture*, Discrete Dyn. Nat. Soc. 2006,
  Article ID 37264, 1–5: equations (1.2), (1.6), (1.7) and (1.9), and Theorem 1.3.
* J. M. Cushing and S. M. Henson, *A periodically forced Beverton–Holt equation*,
  J. Difference Equ. Appl. 8 (2002) 1119–1120.
-/

@[expose] public section

namespace Domains.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage

open Finset
open Domains.Biology.Ecology.BevertonHoltCushingHenson (orbit)

-- For a `p`-periodic `f : ℕ → ℝ`, shifting the summation index by `k` leaves the sum over
-- `t < p` unchanged.
private theorem sum_range_add_of_periodic {f : ℕ → ℝ} {p : ℕ} (hf : Function.Periodic f p)
    (k : ℕ) : ∑ t ∈ range p, f (t + k) = ∑ t ∈ range p, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have h := (Finset.sum_range_succ (fun t => f (t + k)) p).symm.trans
      (Finset.sum_range_succ' (fun t => f (t + k)) p)
    have hp : f (p + k) = f (0 + k) := by rw [zero_add, add_comm, hf k]
    rw [hp] at h
    have h' := add_right_cancel h
    simp only [show ∀ t, t + 1 + k = t + (k + 1) from fun t => by omega] at h'
    exact h'.symm

/-- **Second Cushing–Henson theorem** (Elaydi and Sacker 2005; Kon 2004; Kocic 2005; Stević
2006, Theorem 1.3). For `ν > 1`, `p ≥ 1`, a `p`-periodic sequence of carrying capacities
`K_t > 0`, and `x₀ > 0` whose Beverton–Holt orbit is `p`-periodic, the average of that positive
`p`-periodic solution over a period is at most the average carrying capacity, and strictly
smaller whenever `K` is not constant.

Sources: Cushing and Henson (2002), Conjecture 2; Stević (2006), Theorem 1.3. -/
theorem periodic_average_lt {ν : ℝ} (hν : 1 < ν) {p : ℕ} (hp : 0 < p)
    {K : ℕ → ℝ} (hK : ∀ t, 0 < K t) (hKp : Function.Periodic K p) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hper : Function.Periodic (orbit ν K x₀) p) :
    (∑ t ∈ range p, orbit ν K x₀ t) / p ≤ (∑ t ∈ range p, K t) / p ∧
      ((∃ s t, K s ≠ K t) → (∑ t ∈ range p, orbit ν K x₀ t) / p < (∑ t ∈ range p, K t) / p) := by
  set x := orbit ν K x₀ with hx_def
  have hν₀ : 0 < ν := zero_lt_one.trans hν
  set a : ℝ := ν⁻¹ with ha_def
  have ha : 0 < a := inv_pos.mpr hν₀
  have ha₁ : a < 1 := inv_lt_one_of_one_lt₀ hν
  have hxpos : ∀ t, 0 < x t :=
    Domains.Biology.Ecology.BevertonHoltCushingHenson.orbit_pos hν hK hx₀
  -- the reciprocal recurrence `y_{t+1} = a y_t + (1 - a) / K_t`
  have hrec : ∀ t, (x (t + 1))⁻¹ = a * (x t)⁻¹ + (1 - a) * (K t)⁻¹ := fun t => by
    rw [Domains.Biology.Ecology.BevertonHoltCushingHenson.inv_orbit_succ hν hK hx₀ t]
    congr 1
    rw [ha_def]
    field_simp [hν₀.ne', (hK t).ne']
  -- `n` steps of it
  have hiter : ∀ t n, (x (t + n))⁻¹ = a ^ n * (x t)⁻¹ +
      ∑ k ∈ range n, a ^ (n - 1 - k) * ((1 - a) * (K (t + k))⁻¹) := by
    intro t n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : t + (n + 1) = t + n + 1 := by omega
      rw [h1, hrec, ih, Finset.sum_range_succ]
      have h2 : ∀ k ∈ range n, a * (a ^ (n - 1 - k) * ((1 - a) * (K (t + k))⁻¹)) =
          a ^ (n + 1 - 1 - k) * ((1 - a) * (K (t + k))⁻¹) := fun k hk => by
        have hk' := Finset.mem_range.1 hk
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl h2,
        show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, pow_succ]
      ring
  -- the weights and the weighted-harmonic-mean formula for `y_t`
  have hap : 0 < 1 - a ^ p := sub_pos.mpr (pow_lt_one₀ ha.le ha₁ hp.ne')
  set c : ℕ → ℝ := fun k => (1 - a) * a ^ (p - 1 - k) / (1 - a ^ p) with hc_def
  have hc : ∀ k, 0 < c k := fun k => div_pos (mul_pos (sub_pos.mpr ha₁) (pow_pos ha _)) hap
  have hcsum : ∑ k ∈ range p, c k = 1 := by
    have hrefl : ∑ k ∈ range p, a ^ (p - 1 - k) = ∑ k ∈ range p, a ^ k :=
      Finset.sum_range_reflect (fun k => a ^ k) p
    have hsplit : ∑ k ∈ range p, c k =
        (1 - a) / (1 - a ^ p) * ∑ k ∈ range p, a ^ (p - 1 - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp only [hc_def]; ring
    have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha₁.ne
    rw [hsplit, hrefl, geom_sum_eq ha₁.ne p]
    field_simp [hap.ne', h1]
    ring
  have hy : ∀ t, (x t)⁻¹ = ∑ k ∈ range p, c k * (K (t + k))⁻¹ := fun t => by
    have h := hiter t p
    rw [hper t] at h
    have h' : (x t)⁻¹ * (1 - a ^ p) =
        ∑ k ∈ range p, a ^ (p - 1 - k) * ((1 - a) * (K (t + k))⁻¹) := by linarith
    rw [← eq_div_iff hap.ne'] at h'
    rw [h', Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by simp only [hc_def]; ring
  -- Jensen's inequality for `z ↦ 1/z`
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) fun z : ℝ => z⁻¹ := by
    simpa only [zpow_neg_one] using strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)
  have hKmem : ∀ t, ∀ k ∈ range p, K (t + k) ∈ Set.Ioi (0 : ℝ) := fun t k _ => hK (t + k)
  have hle : ∀ t, x t ≤ ∑ k ∈ range p, c k * K (t + k) := fun t => by
    have hJ := hsc.convexOn.map_sum_le (t := range p) (w := c) (p := fun k => K (t + k))
      (fun k _ => (hc k).le) hcsum (hKmem t)
    simp only [smul_eq_mul] at hJ
    rw [← hy t] at hJ
    have hpos : 0 < ∑ k ∈ range p, c k * K (t + k) :=
      Finset.sum_pos (fun k _ => mul_pos (hc k) (hK (t + k))) ⟨0, Finset.mem_range.2 hp⟩
    exact (inv_le_inv₀ hpos (hxpos t)).1 hJ
  -- summing over a period
  have hsum : ∑ t ∈ range p, ∑ k ∈ range p, c k * K (t + k) = ∑ t ∈ range p, K t := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_range_add_of_periodic hKp, ← Finset.sum_mul, hcsum,
      one_mul]
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨(div_le_div_iff_of_pos_right hpR).2 ?_, fun hnc => (div_lt_div_iff_of_pos_right hpR).2 ?_⟩
  · rw [← hsum]
    exact Finset.sum_le_sum fun t _ => hle t
  · rw [← hsum]
    refine Finset.sum_lt_sum (fun t _ => hle t) ⟨0, Finset.mem_range.2 hp, ?_⟩
    obtain ⟨s, s', hss'⟩ := hnc
    have hne : ∃ j ∈ range p, ∃ k ∈ range p, K (0 + j) ≠ K (0 + k) :=
      ⟨s % p, Finset.mem_range.2 (Nat.mod_lt s hp), s' % p, Finset.mem_range.2 (Nat.mod_lt s' hp),
        by rw [zero_add, zero_add, hKp.map_mod_nat, hKp.map_mod_nat]; exact hss'⟩
    have hJ := hsc.map_sum_lt (t := range p) (w := c) (p := fun k => K (0 + k))
      (fun k _ => hc k) hcsum (hKmem 0) hne
    simp only [smul_eq_mul] at hJ
    rw [← hy 0] at hJ
    have hpos : 0 < ∑ k ∈ range p, c k * K (0 + k) :=
      Finset.sum_pos (fun k _ => mul_pos (hc k) (hK (0 + k))) ⟨0, Finset.mem_range.2 hp⟩
    exact (inv_lt_inv₀ hpos (hxpos 0)).1 hJ

end Domains.Biology.Ecology.BevertonHoltCushingHensonPeriodicAverage
