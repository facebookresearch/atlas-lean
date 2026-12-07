/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.OptimalEndGameDefections.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Topology.Order.Compact

/-!
# Optimal end-game defections and the loner cutoff

In the iterated survival game of `Domains.Biology.Ecology.IteratedSurvivalGame`, against the
fully cooperative partner `S₀`, defecting in the last `j` of `n` steps changes the survival
probability by `a^(2n)` times the gain `defectionGain a b c q j`, where `q` is the loner survival
probability. Under the Prisoner's Dilemma assumptions, the gain, extended to real indices, has at
most one critical point. Below the loner cutoff `lonerCutoff a b c` it has a positive maximizer,
the switch point `optimalSwitchPoint a b c q` away from `q = a²`, `bc` and `c`, and the optimal
number of end-game defections is its floor or ceiling, the same in every game long enough. At or
above the cutoff, full defection is the best reply in every game
(`optimal_defections_and_loner_cutoff`).

The definitions are in `Domains.Biology.Ecology.OptimalEndGameDefections.Defs`.

## Main results

* `optimal_defections_and_loner_cutoff`: the optimal number of end-game defections and the loner
  cutoff.

## Implementation notes

Write `x = bc/a²`, `y = q/a²` and `G` for the gain. The proof goes through private lemmas:

* `survivalProb_sub_zero`: the gain at integer indices, from `survivalProb_of_le`;
  `defectionGain_eq`: the source's Eq. (19) for every real index.
* The derivative of `G` is `P xᵗ + Q yᵗ` away from `q = a²` and `q = bc`, `xᵗ (A + B t)` with
  `B ≠ 0` at `q = bc`, and `K xᵗ - a(1 - a)/a²` at `q = a²`. Derived here: it vanishes at most
  once (`deriv_defectionGain_unique`), since `P = Q = 0` would need `q = c` and then `c = a`; the
  source says that the slope changes sign at most once (Sect. 3).
* `eventually_lt_defectionGain_one`, `exists_unimodal`: below the cutoff the gain eventually falls
  below its value at one defection, so it has a maximizer `t > 0` on `[0, ∞)`, and it increases
  strictly before `t` and decreases strictly after it (Darboux's theorem rules out a second sign
  change of the derivative).
* `optimum`: the first `j ≥ 1` at which one more defection lowers the gain. It is `⌊t⌋` or
  `⌈t⌉` and maximizes the gain over all integers (`optimum_props`), which gives the best replies
  in every game through `bestReply_iff`.
* `step_pos_of_nonneg`: `a^(2j+2) (G(j + 1) - G(j))` is the source's polynomial (59) in `q`.
  Derived here: divided by `qʲ` it increases with `q`, so a nonnegative step stays positive for
  larger `q`, and the optimum is nondecreasing; the source proves this monotonicity through a
  differential inequality (Appendix 1, Eqs. (58)–(62)). Near `q = 0` the step at `j = 1` is
  negative, so the optimum is one defection; at the cutoff every step is positive, so near it the
  optimum exceeds any bound.
* `step_pos_of_le`: derived here, at or above the cutoff
  `G(j + 1) - G(j) ≥ xʲ (c - a)/a² > 0`, because the coefficient of `yʲ` is nonnegative there.
* `eq_optimalSwitchPoint`: solving `P xᵗ + Q yᵗ = 0` gives the source's Eq. (15).

## References

* O. Salagnac and J. Wakeley, "The consequences of switching strategies in a two-player iterated
  survival game", Journal of Mathematical Biology 82 (2021), Article 17, Sect. 3, Eqs. (14)–(26),
  and Appendix 1.
-/

@[expose] public section

namespace Domains.Biology.Ecology.OptimalEndGameDefections

open Domains.Biology.Ecology.IteratedSurvivalGame Filter Finset
open scoped Topology

/-! ### The standing assumptions -/

-- The source's assumptions (17) and (18), with `0 < b` and `c < 1`.
private structure Hyp (a b c : ℝ) : Prop where
  hb : 0 < b
  hba : b < a
  hac : a < c
  hc1 : c < 1
  hcoop : (b + c) / 2 < a

section Hyp

variable {a b c : ℝ}

private theorem Hyp.ha (h : Hyp a b c) : 0 < a := h.hb.trans h.hba

private theorem Hyp.ha1 (h : Hyp a b c) : a < 1 := h.hac.trans h.hc1

private theorem Hyp.hc (h : Hyp a b c) : 0 < c := h.ha.trans h.hac

private theorem Hyp.hbc (h : Hyp a b c) : b * c < a ^ 2 := by
  have := h.hcoop
  have := h.hb
  have := h.hc
  nlinarith [sq_nonneg (b - c)]

private theorem Hyp.hbc0 (h : Hyp a b c) : 0 < b * c := mul_pos h.hb h.hc

private theorem Hyp.ha2 (h : Hyp a b c) : 0 < a ^ 2 := pow_pos h.ha 2

-- `x = bc / a²` lies in `(0, 1)`.
private theorem Hyp.hx (h : Hyp a b c) : 0 < b * c / a ^ 2 := div_pos h.hbc0 h.ha2

private theorem Hyp.hx1 (h : Hyp a b c) : b * c / a ^ 2 < 1 := by
  rw [div_lt_one h.ha2]
  exact h.hbc

private theorem Hyp.hK (h : Hyp a b c) : 0 < c - a + a ^ 2 - b * c := by
  have := h.hac
  have := h.hbc
  linarith

-- The cutoff is `a c (a - b) / (c - a + a² - bc)`.
private theorem Hyp.lonerCutoff_eq (h : Hyp a b c) :
    lonerCutoff a b c = a * c * (a - b) / (c - a + a ^ 2 - b * c) := by
  have := h.hK.ne'
  unfold lonerCutoff
  field_simp
  ring

private theorem Hyp.lonerCutoff_gt (h : Hyp a b c) : a ^ 2 < lonerCutoff a b c := by
  rw [h.lonerCutoff_eq, lt_div_iff₀ h.hK]
  have := h.ha
  have := h.ha1
  have := h.hbc
  nlinarith [mul_pos h.ha (mul_pos (sub_pos.2 h.ha1) (sub_pos.2 h.hbc))]

private theorem Hyp.lonerCutoff_lt (h : Hyp a b c) : lonerCutoff a b c < a := by
  rw [h.lonerCutoff_eq, div_lt_iff₀ h.hK]
  nlinarith [mul_pos h.ha (mul_pos (sub_pos.2 h.hac) (sub_pos.2 h.ha1))]

end Hyp

/-! ### The gain at integer indices -/

private theorem powerDifference_natCast (u v : ℝ) (j : ℕ) :
    powerDifference u v j = ∑ k ∈ range j, u ^ k * v ^ (j - 1 - k) := by
  unfold powerDifference
  split_ifs with h
  · subst h
    rw [geom_sum₂_self]
    rcases j with _ | j
    · simp
    · rw [show ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) by push_cast; ring, Real.rpow_natCast]
      simp
  · rw [Real.rpow_natCast, Real.rpow_natCast, geom₂_sum h]

private theorem defectionGain_natCast (a b c q : ℝ) (j : ℕ) :
    defectionGain a b c q j = (b * c / a ^ 2) ^ j - 1 +
      c * (1 - b) / a ^ 2 * ∑ k ∈ range j, (q / a ^ 2) ^ k * (b * c / a ^ 2) ^ (j - 1 - k) -
      a * (1 - a) / a ^ 2 * ∑ k ∈ range j, (q / a ^ 2) ^ k := by
  simp only [defectionGain, powerDifference_natCast, Real.rpow_natCast, one_pow, mul_one]

private theorem defectionGain_zero (a b c q : ℝ) : defectionGain a b c q 0 = 0 := by
  simpa using defectionGain_natCast a b c q 0

private theorem defectionGain_one {a b c q : ℝ} (ha : a ≠ 0) :
    defectionGain a b c q 1 = (c - a) / a ^ 2 := by
  have h := defectionGain_natCast a b c q 1
  simp only [Nat.cast_one, range_one, sum_singleton, pow_zero, Nat.sub_self, one_mul,
    pow_one] at h
  rw [h]
  field_simp
  ring

-- Per-term identities for the payoff difference.
private theorem term_bc {a b c q : ℝ} (ha : a ≠ 0) {j m k : ℕ} (hk : k < j) :
    a ^ (2 * (j + m)) * (c * (1 - b) / a ^ 2 * ((q / a ^ 2) ^ k * (b * c / a ^ 2) ^ (j - 1 - k))) =
      c * (1 - b) * a ^ (2 * m) * (q ^ k * (b * c) ^ (j - 1 - k)) := by
  obtain ⟨e, rfl⟩ : ∃ e, j = k + 1 + e := ⟨j - 1 - k, by omega⟩
  rw [show k + 1 + e - 1 - k = e by omega, div_pow, div_pow]
  field_simp
  ring

private theorem term_a {a q : ℝ} (ha : a ≠ 0) {j m k : ℕ} (hk : k < j) :
    a ^ (2 * (j + m)) * (a * (1 - a) / a ^ 2 * (q / a ^ 2) ^ k) =
      a * (1 - a) * (q ^ k * (a ^ 2) ^ (j + m - 1 - k)) := by
  obtain ⟨e, rfl⟩ : ∃ e, j = k + 1 + e := ⟨j - 1 - k, by omega⟩
  rw [show k + 1 + e + m - 1 - k = e + m by omega, div_pow]
  field_simp
  ring

-- **The gain against `S₀`** (Eq. (19) at integer indices): for `j ≤ n`,
-- `A(S_j; S₀) - A(S₀; S₀) = a^(2n) · defectionGain a b c q j`.
private theorem survivalProb_sub_zero (a b c d q : unitInterval) (ha : (a : ℝ) ≠ 0) {n j : ℕ}
    (hj : j ≤ n) :
    survivalProb a b c d q n j 0 - survivalProb a b c d q n 0 0 =
      (a : ℝ) ^ (2 * n) * defectionGain a b c q j := by
  rw [survivalProb_of_le a b c d q (Nat.zero_le j) hj,
    survivalProb_of_le a b c d q le_rfl (Nat.zero_le n), defectionGain_natCast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [Nat.sub_zero, mul_zero, pow_zero, range_zero, sum_empty, mul_one, add_zero,
    Nat.add_sub_cancel_left, Nat.sub_self]
  have hT : ∑ k ∈ range (j + m), (q : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (j + m - 1 - k) =
      ∑ k ∈ range j, (q : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (j + m - 1 - k) +
        (q : ℝ) ^ j * ∑ k ∈ range m, (q : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (m - 1 - k) := by
    rw [sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show j + m - 1 - (j + k) = m - 1 - k by omega, pow_add]
    ring
  have h1 : (a : ℝ) ^ (2 * (j + m)) * (c * (1 - b) / (a : ℝ) ^ 2 *
      ∑ k ∈ range j, ((q : ℝ) / (a : ℝ) ^ 2) ^ k * ((b : ℝ) * c / (a : ℝ) ^ 2) ^ (j - 1 - k)) =
      c * (1 - b) * (a : ℝ) ^ (2 * m) *
        ∑ k ∈ range j, (q : ℝ) ^ k * ((b : ℝ) * c) ^ (j - 1 - k) := by
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun k hk => term_bc ha (mem_range.1 hk)
  have h2 : (a : ℝ) ^ (2 * (j + m)) * (a * (1 - a) / (a : ℝ) ^ 2 *
      ∑ k ∈ range j, ((q : ℝ) / (a : ℝ) ^ 2) ^ k) =
      a * (1 - a) * ∑ k ∈ range j, (q : ℝ) ^ k * ((a : ℝ) ^ 2) ^ (j + m - 1 - k) := by
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun k hk => term_a ha (mem_range.1 hk)
  have h3 : (a : ℝ) ^ (2 * (j + m)) * ((b : ℝ) * c / (a : ℝ) ^ 2) ^ j =
      (a : ℝ) ^ (2 * m) * ((b : ℝ) * c) ^ j := by
    rw [div_pow]
    field_simp
    ring
  rw [hT]
  linear_combination h2 - h1 - h3

/-! ### The gain at real indices -/

-- Eq. (19) for every real `t`, away from `q = a²` and `q = bc`.
private theorem defectionGain_eq {a b c q : ℝ} (ha : a ≠ 0) (h₁ : q ≠ a ^ 2) (h₂ : q ≠ b * c)
    (t : ℝ) :
    defectionGain a b c q t = (q - c) / (q - b * c) * (b * c / a ^ 2) ^ t +
      (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * (q / a ^ 2) ^ t -
      (q - a) / (q - a ^ 2) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hyx : q / a ^ 2 ≠ b * c / a ^ 2 := fun h => h₂ (by field_simp at h; linarith)
  have hy1 : q / a ^ 2 ≠ 1 := fun h => h₁ (by field_simp at h; linarith)
  have hs1 : q - a ^ 2 ≠ 0 := sub_ne_zero.2 h₁
  have hs2 : q - b * c ≠ 0 := sub_ne_zero.2 h₂
  have hs3 : q / a ^ 2 - b * c / a ^ 2 ≠ 0 := sub_ne_zero.2 hyx
  have hs4 : q / a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hy1
  simp only [defectionGain, powerDifference, hyx, hy1, ↓reduceIte, Real.one_rpow]
  rw [show q / a ^ 2 - b * c / a ^ 2 = (q - b * c) / a ^ 2 by ring,
    show q / a ^ 2 - 1 = (q - a ^ 2) / a ^ 2 by field_simp]
  field_simp
  ring

/-! ### Derivatives -/

-- The derivative away from `q = a²` and `q = bc`: `P xᵗ + Q yᵗ`.
private theorem hasDerivAt_defectionGain {a b c q : ℝ} (ha : a ≠ 0) (hx : 0 < b * c / a ^ 2)
    (hy : 0 < q / a ^ 2) (h₁ : q ≠ a ^ 2) (h₂ : q ≠ b * c) (t : ℝ) :
    HasDerivAt (defectionGain a b c q)
      ((q - c) / (q - b * c) * Real.log (b * c / a ^ 2) * (b * c / a ^ 2) ^ t +
        (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * Real.log (q / a ^ 2) *
          (q / a ^ 2) ^ t) t := by
  have hfun : defectionGain a b c q = fun t => (q - c) / (q - b * c) * (b * c / a ^ 2) ^ t +
      (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * (q / a ^ 2) ^ t -
      (q - a) / (q - a ^ 2) := funext (defectionGain_eq ha h₁ h₂)
  rw [hfun]
  have h1 := (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt
  have h2 := (Real.hasStrictDerivAt_const_rpow hy t).hasDerivAt
  convert ((h1.const_mul ((q - c) / (q - b * c))).add (h2.const_mul
    (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)))).sub_const
    ((q - a) / (q - a ^ 2)) using 1
  ring

-- At `q = bc`, writing `x = bc / a²`, the gain is
-- `xᵗ - 1 + c(1 - b)/a² · t xᵗ / x - a(1 - a)/a² · (xᵗ - 1)/(x - 1)`.
private theorem defectionGain_bc (a b c : ℝ) (hx : 0 < b * c / a ^ 2)
    (hx1 : b * c / a ^ 2 ≠ 1) :
    defectionGain a b c (b * c) = fun t => (b * c / a ^ 2) ^ t - 1 +
      c * (1 - b) / a ^ 2 * (t * (b * c / a ^ 2) ^ t / (b * c / a ^ 2)) -
      a * (1 - a) / a ^ 2 * (((b * c / a ^ 2) ^ t - 1) / (b * c / a ^ 2 - 1)) := by
  funext t
  simp only [defectionGain, powerDifference, ↓reduceIte, hx1, Real.one_rpow]
  rw [Real.rpow_sub_one hx.ne']
  ring

private theorem hasDerivAt_defectionGain_bc {a b c : ℝ} (hx : 0 < b * c / a ^ 2)
    (hx1 : b * c / a ^ 2 ≠ 1) (t : ℝ) :
    HasDerivAt (defectionGain a b c (b * c))
      ((b * c / a ^ 2) ^ t * ((Real.log (b * c / a ^ 2) + c * (1 - b) / a ^ 2 / (b * c / a ^ 2) -
        a * (1 - a) / a ^ 2 * Real.log (b * c / a ^ 2) / (b * c / a ^ 2 - 1)) +
        c * (1 - b) / a ^ 2 * Real.log (b * c / a ^ 2) / (b * c / a ^ 2) * t)) t := by
  rw [defectionGain_bc a b c hx hx1]
  have h1 := (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt
  have ht := (hasDerivAt_id' t).mul h1
  have hx0 := hx.ne'
  have hx1' : b * c / a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hx1
  convert ((h1.sub_const 1).add ((ht.div_const (b * c / a ^ 2)).const_mul
    (c * (1 - b) / a ^ 2))).sub (((h1.sub_const 1).div_const (b * c / a ^ 2 - 1)).const_mul
    (a * (1 - a) / a ^ 2)) using 1
  field_simp
  ring

-- At `q = a²`, the gain is `xᵗ - 1 + c(1 - b)/a² · (1 - xᵗ)/(1 - x) - a(1 - a)/a² · t`.
private theorem defectionGain_a2 {a b c : ℝ} (ha : a ≠ 0) (hx1 : b * c / a ^ 2 ≠ 1) :
    defectionGain a b c (a ^ 2) = fun t => (b * c / a ^ 2) ^ t - 1 +
      c * (1 - b) / a ^ 2 * ((1 - (b * c / a ^ 2) ^ t) / (1 - b * c / a ^ 2)) -
      a * (1 - a) / a ^ 2 * t := by
  funext t
  have h1x : (1 : ℝ) ≠ b * c / a ^ 2 := Ne.symm hx1
  simp only [defectionGain, powerDifference, div_self (pow_ne_zero 2 ha), h1x, ↓reduceIte,
    Real.one_rpow, mul_one]

private theorem hasDerivAt_defectionGain_a2 {a b c : ℝ} (ha : a ≠ 0) (hx : 0 < b * c / a ^ 2)
    (hx1 : b * c / a ^ 2 ≠ 1) (t : ℝ) :
    HasDerivAt (defectionGain a b c (a ^ 2))
      ((b * c / a ^ 2) ^ t * (Real.log (b * c / a ^ 2) -
        c * (1 - b) / a ^ 2 * Real.log (b * c / a ^ 2) / (1 - b * c / a ^ 2)) -
        a * (1 - a) / a ^ 2) t := by
  rw [defectionGain_a2 ha hx1]
  have h1 := (Real.hasStrictDerivAt_const_rpow hx t).hasDerivAt
  have hx1' : 1 - b * c / a ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  convert ((h1.sub_const 1).add (((h1.const_sub 1).div_const (1 - b * c / a ^ 2)).const_mul
    (c * (1 - b) / a ^ 2))).sub ((hasDerivAt_id' t).const_mul (a * (1 - a) / a ^ 2)) using 1
  field_simp
  ring

private theorem differentiable_defectionGain {a b c q : ℝ} (h : Hyp a b c) (hq : 0 < q) :
    Differentiable ℝ (defectionGain a b c q) := by
  intro t
  by_cases h₁ : q = a ^ 2
  · subst h₁
    exact (hasDerivAt_defectionGain_a2 h.ha.ne' h.hx h.hx1.ne t).differentiableAt
  by_cases h₂ : q = b * c
  · subst h₂
    exact (hasDerivAt_defectionGain_bc h.hx h.hx1.ne t).differentiableAt
  exact (hasDerivAt_defectionGain h.ha.ne' h.hx (div_pos hq h.ha2) h₁ h₂ t).differentiableAt

-- Two real powers with distinct positive bases agree in ratio at one exponent only.
private theorem eq_of_rpow_mul_rpow {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (h : x ^ u * y ^ v = x ^ v * y ^ u) : u = v := by
  have hl := congrArg Real.log h
  rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
    Real.log_rpow hx, Real.log_rpow hy, Real.log_rpow hx, Real.log_rpow hy] at hl
  have hne : Real.log x - Real.log y ≠ 0 := sub_ne_zero.2 fun he =>
    hxy (Real.log_injOn_pos (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) he)
  have : (u - v) * (Real.log x - Real.log y) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)

-- **At most one critical point.**
private theorem deriv_defectionGain_unique {a b c q : ℝ} (h : Hyp a b c) (hq : 0 < q) {u v : ℝ}
    (hu : deriv (defectionGain a b c q) u = 0) (hv : deriv (defectionGain a b c q) v = 0) :
    u = v := by
  have hx := h.hx
  have hlx : Real.log (b * c / a ^ 2) < 0 := Real.log_neg hx h.hx1
  have hC₁ : 0 < c * (1 - b) / a ^ 2 :=
    div_pos (mul_pos h.hc (sub_pos.2 (h.hba.trans h.ha1))) h.ha2
  have hC₂ : 0 < a * (1 - a) / a ^ 2 := div_pos (mul_pos h.ha (sub_pos.2 h.ha1)) h.ha2
  by_cases h₁ : q = a ^ 2
  · subst h₁
    rw [(hasDerivAt_defectionGain_a2 h.ha.ne' hx h.hx1.ne u).deriv] at hu
    rw [(hasDerivAt_defectionGain_a2 h.ha.ne' hx h.hx1.ne v).deriv] at hv
    set K := Real.log (b * c / a ^ 2) - c * (1 - b) / a ^ 2 * Real.log (b * c / a ^ 2) /
      (1 - b * c / a ^ 2)
    have hK : K ≠ 0 := by
      rintro hK
      rw [hK, mul_zero, zero_sub] at hu
      linarith
    have hxuv : (b * c / a ^ 2) ^ u = (b * c / a ^ 2) ^ v :=
      mul_right_cancel₀ hK (by linarith)
    exact eq_of_rpow_mul_rpow (u := u) (v := v) hx one_pos h.hx1.ne
      (by simp only [Real.one_rpow, mul_one]; exact hxuv)
  by_cases h₂ : q = b * c
  · subst h₂
    rw [(hasDerivAt_defectionGain_bc hx h.hx1.ne u).deriv] at hu
    rw [(hasDerivAt_defectionGain_bc hx h.hx1.ne v).deriv] at hv
    have hu' := (mul_eq_zero.1 hu).resolve_left (Real.rpow_pos_of_pos hx _).ne'
    have hv' := (mul_eq_zero.1 hv).resolve_left (Real.rpow_pos_of_pos hx _).ne'
    have hB : c * (1 - b) / a ^ 2 * Real.log (b * c / a ^ 2) / (b * c / a ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hC₁.ne' hlx.ne) hx.ne'
    have : c * (1 - b) / a ^ 2 * Real.log (b * c / a ^ 2) / (b * c / a ^ 2) * (u - v) = 0 := by
      linear_combination hu' - hv'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hB)
  have hy : 0 < q / a ^ 2 := div_pos hq h.ha2
  rw [(hasDerivAt_defectionGain h.ha.ne' hx hy h₁ h₂ u).deriv] at hu
  rw [(hasDerivAt_defectionGain h.ha.ne' hx hy h₁ h₂ v).deriv] at hv
  have hxy : b * c / a ^ 2 ≠ q / a ^ 2 := fun he =>
    h₂ ((div_left_inj₀ h.ha2.ne').1 he).symm
  by_cases hP : (q - c) / (q - b * c) * Real.log (b * c / a ^ 2) = 0
  · -- then `q = c`, where the other coefficient does not vanish
    exfalso
    have hqc : q = c := by
      have hα : (q - c) / (q - b * c) = 0 := (mul_eq_zero.1 hP).resolve_right hlx.ne
      rcases div_eq_zero_iff.1 hα with h' | h'
      · linarith
      · exact absurd (sub_eq_zero.1 h') h₂
    have hQ : (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * Real.log (q / a ^ 2) =
        0 := by
      rw [hP, zero_mul, zero_add] at hu
      exact (mul_eq_zero.1 hu).resolve_right (Real.rpow_pos_of_pos hy _).ne'
    rw [hqc] at hQ
    have hcb : c - b * c ≠ 0 := by
      have := h.hc
      have := h.hba.trans h.ha1
      nlinarith
    have hca : c - a ^ 2 ≠ 0 := by
      have := h.hac
      have := h.ha1
      have := h.ha
      nlinarith
    have hly : Real.log (c / a ^ 2) ≠ 0 := by
      refine (Real.log_pos ?_).ne'
      rw [one_lt_div h.ha2]
      nlinarith [h.hac, h.ha1, h.ha]
    have hβ : c * (1 - b) / (c - b * c) - a * (1 - a) / (c - a ^ 2) ≠ 0 := by
      rw [show c * (1 - b) / (c - b * c) = 1 by rw [div_eq_one_iff_eq hcb]; ring, sub_ne_zero]
      intro he
      rw [eq_div_iff hca] at he
      have := h.hac
      linarith
    exact (mul_ne_zero hβ hly) hQ
  have h1 : (q - c) / (q - b * c) * Real.log (b * c / a ^ 2) *
      ((b * c / a ^ 2) ^ u * (q / a ^ 2) ^ v - (b * c / a ^ 2) ^ v * (q / a ^ 2) ^ u) = 0 := by
    linear_combination (q / a ^ 2) ^ v * hu - (q / a ^ 2) ^ u * hv
  exact eq_of_rpow_mul_rpow hx hy hxy (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hP))

/-! ### The gain for large indices -/

-- Above `a²`, the coefficient of `yᵗ` is negative exactly below the cutoff.
private theorem coeff_neg_iff {a b c q : ℝ} (h : Hyp a b c) (hq : a ^ 2 < q) :
    c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2) < 0 ↔ q < lonerCutoff a b c := by
  have h1 : 0 < q - b * c := by linarith [h.hbc]
  have h2 : 0 < q - a ^ 2 := by linarith
  have hid : a * (1 - a) * (q - b * c) - c * (1 - b) * (q - a ^ 2) =
      a * c * (a - b) - q * (c - a + a ^ 2 - b * c) := by ring
  rw [h.lonerCutoff_eq, lt_div_iff₀ h.hK, sub_neg, div_lt_div_iff₀ h1 h2]
  constructor <;> intro hh <;> linarith

private theorem tendsto_rpow_of_lt_one {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun t : ℝ => x ^ t) atTop (𝓝 0) :=
  tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1

-- Below the cutoff, the gain is eventually below its value at one defection.
private theorem eventually_lt_defectionGain_one {a b c q : ℝ} (h : Hyp a b c) (hq : 0 < q)
    (hqc : q < lonerCutoff a b c) :
    ∀ᶠ t in atTop, defectionGain a b c q t < defectionGain a b c q 1 := by
  have hx := h.hx
  have hx1 := h.hx1
  have hg1 : 0 < defectionGain a b c q 1 := by
    rw [defectionGain_one h.ha.ne']
    exact div_pos (sub_pos.2 h.hac) h.ha2
  have hX := tendsto_rpow_of_lt_one hx hx1
  by_cases h₁ : q = a ^ 2
  · subst h₁
    have hF : Tendsto (fun t : ℝ => (b * c / a ^ 2) ^ t - 1 +
        c * (1 - b) / a ^ 2 * ((1 - (b * c / a ^ 2) ^ t) / (1 - b * c / a ^ 2))) atTop
        (𝓝 (0 - 1 + c * (1 - b) / a ^ 2 * ((1 - 0) / (1 - b * c / a ^ 2)))) :=
      (hX.sub_const 1).add (((hX.const_sub 1).div_const _).const_mul _)
    have hG : Tendsto (fun t : ℝ => -(a * (1 - a) / a ^ 2) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos
        (div_pos (mul_pos h.ha (sub_pos.2 h.ha1)) h.ha2))
    have hlim := hG.atBot_add hF
    refine (tendsto_atBot.1 hlim (defectionGain a b c (a ^ 2) 1 - 1)).mono fun t ht => ?_
    rw [congrFun (defectionGain_a2 h.ha.ne' hx1.ne) t]
    linarith
  by_cases h₂ : q = b * c
  · subst h₂
    have hlx : Real.log (b * c / a ^ 2) < 0 := Real.log_neg hx hx1
    have hT : Tendsto (fun t : ℝ => t * (b * c / a ^ 2) ^ t) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log (b * c / a ^ 2))
        (neg_pos.2 hlx)).congr fun t => ?_
      rw [Real.rpow_one, neg_neg, Real.rpow_def_of_pos hx, mul_comm (Real.log _) t]
    have hlim : Tendsto (defectionGain a b c (b * c)) atTop
        (𝓝 (0 - 1 + c * (1 - b) / a ^ 2 * (0 / (b * c / a ^ 2)) -
          a * (1 - a) / a ^ 2 * ((0 - 1) / (b * c / a ^ 2 - 1)))) := by
      rw [defectionGain_bc a b c hx hx1.ne]
      exact ((hX.sub_const 1).add ((hT.div_const _).const_mul _)).sub
        (((hX.sub_const 1).div_const _).const_mul _)
    refine hlim.eventually_lt_const (lt_trans ?_ hg1)
    have hxm : b * c / a ^ 2 - 1 < 0 := by linarith
    have hC₂ : 0 < a * (1 - a) / a ^ 2 := div_pos (mul_pos h.ha (sub_pos.2 h.ha1)) h.ha2
    have : 0 < a * (1 - a) / a ^ 2 * ((0 - 1) / (b * c / a ^ 2 - 1)) :=
      mul_pos hC₂ (div_pos_of_neg_of_neg (by norm_num) hxm)
    simp only [zero_div, mul_zero, add_zero]
    linarith
  have hy : 0 < q / a ^ 2 := div_pos hq h.ha2
  have hfun := funext (defectionGain_eq (a := a) (b := b) (c := c) (q := q) h.ha.ne' h₁ h₂)
  rcases lt_or_gt_of_ne h₁ with hlt | hgt
  · -- `q < a²`: both powers tend to zero
    have hY := tendsto_rpow_of_lt_one hy ((div_lt_one h.ha2).2 hlt)
    have hlim : Tendsto (defectionGain a b c q) atTop
        (𝓝 ((q - c) / (q - b * c) * 0 +
          (c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * 0 -
          (q - a) / (q - a ^ 2))) := by
      rw [hfun]
      exact ((hX.const_mul _).add (hY.const_mul _)).sub_const _
    refine hlim.eventually_lt_const (lt_trans ?_ hg1)
    have : 0 < (q - a) / (q - a ^ 2) :=
      div_pos_of_neg_of_neg (by linarith [h.lonerCutoff_lt]) (by linarith)
    linarith
  · -- `a² < q`: the coefficient of `yᵗ` is negative and `yᵗ` grows
    have hβ := (coeff_neg_iff h hgt).2 hqc
    have hY : Tendsto (fun t : ℝ => (q / a ^ 2) ^ t) atTop atTop :=
      tendsto_rpow_atTop_of_base_gt_one _ ((one_lt_div h.ha2).2 hgt)
    have hlim : Tendsto (defectionGain a b c q) atTop atBot := by
      rw [hfun]
      have := (hY.const_mul_atTop_of_neg hβ).atBot_add
        ((hX.const_mul ((q - c) / (q - b * c))).sub_const ((q - a) / (q - a ^ 2)))
      refine this.congr fun t => ?_
      ring
    exact (tendsto_atBot.1 hlim (defectionGain a b c q 1 - 1)).mono fun t ht => by linarith

/-! ### Unimodality -/

-- A differentiable function with `f 0 < f 1`, eventually below `f 1`, whose derivative vanishes
-- at most once on `[0, ∞)`, has a maximizer `t > 0` on `[0, ∞)`; it increases strictly up to `t`
-- and decreases strictly after.
private theorem exists_unimodal {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h01 : f 0 < f 1)
    (hev : ∀ᶠ t in atTop, f t < f 1)
    (hcrit : ∀ u v, 0 ≤ u → 0 ≤ v → deriv f u = 0 → deriv f v = 0 → u = v) :
    ∃ t, 0 < t ∧ IsMaxOn f (Set.Ici 0) t ∧ StrictMonoOn f (Set.Icc 0 t) ∧
      StrictAntiOn f (Set.Ici t) ∧ deriv f t = 0 := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  have hT2 : (2 : ℝ) ≤ max T₀ 2 := le_max_right _ _
  have hfT : f (max T₀ 2) < f 1 := hT₀ _ (le_max_left _ _)
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ max T₀ 2)) hf.continuous.continuousOn
  have h1 : f 1 ≤ f t := hmax ⟨by norm_num, by linarith⟩
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h] at h1
      linarith
    · exact h
  have htT : t < max T₀ 2 := by
    rcases ht.2.eq_or_lt with h | h
    · rw [h] at h1
      linarith
    · exact h
  have hmax' : IsMaxOn f (Set.Ici 0) t := by
    intro s hs
    by_cases hsT : s ≤ max T₀ 2
    · exact hmax ⟨hs, hsT⟩
    · exact (hT₀ s (le_trans (le_max_left _ _) (le_of_not_ge hsT))).le.trans h1
  have hd : deriv f t = 0 := (hmax.isLocalMax (Icc_mem_nhds ht0 htT)).deriv_eq_zero
  have hcont := hf.continuous.continuousOn (s := Set.Icc 0 t)
  refine ⟨t, ht0, hmax', ?_, ?_, hd⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    by_contra hneg
    rw [not_lt] at hneg
    obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope f ht0 hcont hf.differentiableOn
    have hpos : 0 < deriv f ξ := by
      rw [hξd]
      exact div_pos (by linarith) (by linarith)
    obtain ⟨ζ, hζ, hζd⟩ := (Set.ordConnected_Ioo.image_deriv fun x _ => hf x).out
      ⟨s, hs, rfl⟩ ⟨ξ, hξ, rfl⟩ ⟨hneg, hpos.le⟩
    have := hcrit ζ t hζ.1.le ht0.le hζd hd
    linarith [hζ.2]
  · refine strictAntiOn_of_deriv_neg (convex_Ici t) hf.continuous.continuousOn fun s hs => ?_
    rw [interior_Ici] at hs
    by_contra hneg
    rw [not_lt] at hneg
    obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope f htT hf.continuous.continuousOn
      hf.differentiableOn
    have hneg' : deriv f ξ < 0 := by
      rw [hξd]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨ζ, hζ, hζd⟩ := (Set.ordConnected_Ioi.image_deriv fun x _ => hf x).out
      ⟨ξ, hξ.1, rfl⟩ ⟨s, hs, rfl⟩ ⟨hneg'.le, hneg⟩
    have := hcrit ζ t (ht0.le.trans (le_of_lt hζ)) ht0.le hζd hd
    exact absurd this (ne_of_gt hζ)

/-! ### Best replies -/

-- Best replies to `S₀` maximize the gain.
private theorem bestReply_iff (a b c d q : unitInterval) (ha : 0 < (a : ℝ)) (n m : ℕ) :
    BestReply a b c d q n m ↔
      m ≤ n ∧ ∀ k ≤ n, defectionGain a b c q k ≤ defectionGain a b c q m := by
  unfold BestReply
  rw [isMaxOn_iff]
  have hpos : 0 < (a : ℝ) ^ (2 * n) := pow_pos ha _
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun k hk => ?_⟩
    have h1 := hmax k ⟨Nat.zero_le k, hk⟩
    have e1 := survivalProb_sub_zero a b c d q ha.ne' hk
    have e2 := survivalProb_sub_zero a b c d q ha.ne' hm
    have : (a : ℝ) ^ (2 * n) * defectionGain a b c q k ≤
        (a : ℝ) ^ (2 * n) * defectionGain a b c q m := by linarith
    exact le_of_mul_le_mul_left this hpos
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun k hk => ?_⟩
    have e1 := survivalProb_sub_zero a b c d q ha.ne' hk.2
    have e2 := survivalProb_sub_zero a b c d q ha.ne' hm
    have := mul_le_mul_of_nonneg_left (hmax k hk.2) hpos.le
    linarith

-- The steps of the gain at integer indices.
private theorem defectionGain_succ_sub (a b c q : ℝ) (j : ℕ) :
    defectionGain a b c q ((j + 1 : ℕ) : ℝ) - defectionGain a b c q (j : ℝ) =
      (c * (1 - b) / a ^ 2 - a * (1 - a) / a ^ 2) * (q / a ^ 2) ^ j -
      (1 - b * c / a ^ 2) * ((b * c / a ^ 2) ^ j +
        c * (1 - b) / a ^ 2 * ∑ k ∈ range j, (q / a ^ 2) ^ k * (b * c / a ^ 2) ^ (j - 1 - k)) := by
  rw [defectionGain_natCast, defectionGain_natCast]
  have hP : ∑ k ∈ range (j + 1), (q / a ^ 2) ^ k * (b * c / a ^ 2) ^ (j + 1 - 1 - k) =
      b * c / a ^ 2 * ∑ k ∈ range j, (q / a ^ 2) ^ k * (b * c / a ^ 2) ^ (j - 1 - k) +
        (q / a ^ 2) ^ j := by
    rw [sum_range_succ, mul_sum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show j - k = j - 1 - k + 1 by omega, pow_succ]
    ring
  rw [hP, sum_range_succ]
  ring

/-! ### The integer optimum -/

-- The first `j ≥ 1` at which one more defection lowers the gain.
private noncomputable def optimum (a b c q : ℝ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, 1 ≤ j ∧
      defectionGain a b c q ((j + 1 : ℕ) : ℝ) < defectionGain a b c q (j : ℝ)
    then Nat.find h else 0

private theorem optimum_spec {a b c q : ℝ} (hE : ∃ j : ℕ, 1 ≤ j ∧
      defectionGain a b c q ((j + 1 : ℕ) : ℝ) < defectionGain a b c q (j : ℝ)) :
    (1 ≤ optimum a b c q ∧ defectionGain a b c q ((optimum a b c q + 1 : ℕ) : ℝ) <
      defectionGain a b c q (optimum a b c q : ℝ)) ∧
    ∀ m < optimum a b c q, ¬(1 ≤ m ∧
      defectionGain a b c q ((m + 1 : ℕ) : ℝ) < defectionGain a b c q (m : ℝ)) := by
  classical
  unfold optimum
  rw [dite_eq_left hE]
  exact ⟨Nat.find_spec hE, fun m hm => Nat.find_min hE hm⟩

-- For a unimodal gain with maximizer `t`, the integer optimum is `⌊t⌋` or `⌈t⌉`, the gain
-- increases up to it, and it maximizes the gain over all integers.
private theorem optimum_props {a b c q t : ℝ} (ht0 : 0 < t)
    (hinc : StrictMonoOn (defectionGain a b c q) (Set.Icc 0 t))
    (hdec : StrictAntiOn (defectionGain a b c q) (Set.Ici t))
    (h01 : defectionGain a b c q ((0 : ℕ) : ℝ) < defectionGain a b c q ((0 + 1 : ℕ) : ℝ)) :
    (∃ j : ℕ, 1 ≤ j ∧ defectionGain a b c q ((j + 1 : ℕ) : ℝ) < defectionGain a b c q (j : ℝ)) ∧
    1 ≤ optimum a b c q ∧ (optimum a b c q = ⌊t⌋₊ ∨ optimum a b c q = ⌈t⌉₊) ∧
    (∀ k m : ℕ, k ≤ m → m ≤ optimum a b c q →
      defectionGain a b c q k ≤ defectionGain a b c q m) ∧
    ∀ k : ℕ, defectionGain a b c q k ≤ defectionGain a b c q (optimum a b c q) := by
  have hE : ∃ j : ℕ, 1 ≤ j ∧
      defectionGain a b c q ((j + 1 : ℕ) : ℝ) < defectionGain a b c q (j : ℝ) := by
    refine ⟨⌈t⌉₊ + 1, by omega, hdec ?_ ?_ ?_⟩
    · change t ≤ ((⌈t⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith [Nat.le_ceil t]
    · change t ≤ ((⌈t⌉₊ + 1 + 1 : ℕ) : ℝ)
      push_cast
      linarith [Nat.le_ceil t]
    · push_cast
      linarith
  obtain ⟨⟨hJ1, hJd⟩, hJmin⟩ := optimum_spec hE
  have hstep : ∀ j : ℕ, j < optimum a b c q →
      defectionGain a b c q (j : ℝ) ≤ defectionGain a b c q ((j + 1 : ℕ) : ℝ) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h01.le
    · by_contra hlt
      exact hJmin j hj ⟨hj0, lt_of_not_ge hlt⟩
  have hmono : ∀ k m : ℕ, k ≤ m → m ≤ optimum a b c q →
      defectionGain a b c q k ≤ defectionGain a b c q m := by
    intro k m hkm hmJ
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih => exact (ih (by omega)).trans (hstep m (by omega))
  have htJ : t < (optimum a b c q : ℝ) + 1 := by
    by_contra hle
    rw [not_lt] at hle
    have := hinc ⟨Nat.cast_nonneg _, by linarith⟩ ⟨Nat.cast_nonneg _, by push_cast; linarith⟩
      (by push_cast; linarith : (optimum a b c q : ℝ) < ((optimum a b c q + 1 : ℕ) : ℝ))
    linarith
  have hfloor : ⌊t⌋₊ ≤ optimum a b c q := by
    have := Nat.floor_le ht0.le
    by_contra hlt
    rw [not_le] at hlt
    have : (optimum a b c q : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast hlt
    linarith
  have hceil : optimum a b c q ≤ ⌈t⌉₊ := by
    by_contra hlt
    rw [not_le] at hlt
    have hj : ⌈t⌉₊ ≤ optimum a b c q - 1 := by omega
    have htj : t ≤ ((optimum a b c q - 1 : ℕ) : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hj)
    have h1 := hstep (optimum a b c q - 1) (by omega)
    rw [show optimum a b c q - 1 + 1 = optimum a b c q by omega] at h1
    have h2 := hdec htj (htj.trans (by exact_mod_cast Nat.sub_le (optimum a b c q) 1 :
      ((optimum a b c q - 1 : ℕ) : ℝ) ≤ (optimum a b c q : ℝ)))
      (by exact_mod_cast (show optimum a b c q - 1 < optimum a b c q by omega) :
        ((optimum a b c q - 1 : ℕ) : ℝ) < (optimum a b c q : ℝ))
    linarith
  have hglob : ∀ k : ℕ, defectionGain a b c q k ≤ defectionGain a b c q (optimum a b c q) := by
    intro k
    rcases le_or_gt k (optimum a b c q) with hk | hk
    · exact hmono k _ hk le_rfl
    · have ht1 : t ≤ ((optimum a b c q + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h1 : defectionGain a b c q k ≤
          defectionGain a b c q ((optimum a b c q + 1 : ℕ) : ℝ) := by
        rcases (show optimum a b c q + 1 ≤ k by omega).eq_or_lt with h | h
        · rw [h]
        · exact (hdec ht1 (ht1.trans (by exact_mod_cast h.le)) (by exact_mod_cast h)).le
      linarith
  refine ⟨hE, hJ1, ?_, hmono, hglob⟩
  have := Nat.ceil_le_floor_add_one t
  omega

-- **Single crossing** (the source's Eq. (59) and Appendix 1): a nonnegative step at `j ≥ 1`
-- stays positive for larger loner survival.
private theorem step_pos_of_nonneg {a b c q q' : ℝ} (h : Hyp a b c) (hq : 0 < q) (hqq : q < q')
    {j : ℕ} (hj : 1 ≤ j)
    (h0 : 0 ≤ defectionGain a b c q ((j + 1 : ℕ) : ℝ) - defectionGain a b c q (j : ℝ)) :
    0 < defectionGain a b c q' ((j + 1 : ℕ) : ℝ) - defectionGain a b c q' (j : ℝ) := by
  rw [defectionGain_succ_sub] at h0 ⊢
  have hx := h.hx
  have hx1 := h.hx1
  have h1x : 0 < 1 - b * c / a ^ 2 := by linarith
  have hC₁ : 0 < c * (1 - b) / a ^ 2 :=
    div_pos (mul_pos h.hc (sub_pos.2 (h.hba.trans h.ha1))) h.ha2
  have hy : 0 < q / a ^ 2 := div_pos hq h.ha2
  have hρ : 1 < q' / q := (one_lt_div hq).2 hqq
  have hy' : q' / a ^ 2 = q' / q * (q / a ^ 2) := by
    field_simp
  set x := b * c / a ^ 2
  set C₁ := c * (1 - b) / a ^ 2
  set D := c * (1 - b) / a ^ 2 - a * (1 - a) / a ^ 2
  set y := q / a ^ 2
  set ρ := q' / q
  rw [hy'] at ⊢
  have hS : ∑ k ∈ range j, (ρ * y) ^ k * x ^ (j - 1 - k) ≤
      ρ ^ j * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k) := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [mem_range] at hk
    have hsplit : ρ ^ j = ρ ^ (j - k) * ρ ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : 1 ≤ ρ ^ (j - k) := one_le_pow₀ hρ.le
    have h2 : 0 ≤ ρ ^ k * y ^ k * x ^ (j - 1 - k) := by positivity
    rw [mul_pow, hsplit]
    nlinarith
  have hxj : x ^ j < ρ ^ j * x ^ j :=
    lt_mul_of_one_lt_left (pow_pos hx j) (one_lt_pow₀ hρ (by omega))
  have hC := mul_le_mul_of_nonneg_left hS hC₁.le
  have hinner : x ^ j + C₁ * ∑ k ∈ range j, (ρ * y) ^ k * x ^ (j - 1 - k) <
      ρ ^ j * (x ^ j + C₁ * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k)) := by
    have e : ρ ^ j * (x ^ j + C₁ * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k)) =
        ρ ^ j * x ^ j + C₁ * (ρ ^ j * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k)) := by ring
    rw [e]
    linarith
  have hout := mul_lt_mul_of_pos_left hinner h1x
  have hρj : 0 ≤ ρ ^ j := by positivity
  have hD := mul_le_mul_of_nonneg_left (show (1 - x) * (x ^ j + C₁ *
    ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k)) ≤ D * y ^ j by linarith) hρj
  have e2 : D * (ρ * y) ^ j = ρ ^ j * (D * y ^ j) := by rw [mul_pow]; ring
  have e3 : (1 - x) * (ρ ^ j * (x ^ j + C₁ * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k))) =
      ρ ^ j * ((1 - x) * (x ^ j + C₁ * ∑ k ∈ range j, y ^ k * x ^ (j - 1 - k))) := by ring
  rw [e2]
  linarith

-- At or above the cutoff, every step of the gain is positive.
private theorem step_pos_of_le {a b c q : ℝ} (h : Hyp a b c) (hq : lonerCutoff a b c ≤ q)
    (j : ℕ) : defectionGain a b c q (j : ℝ) < defectionGain a b c q ((j + 1 : ℕ) : ℝ) := by
  have hqa : a ^ 2 < q := h.lonerCutoff_gt.trans_le hq
  have h₁ : q ≠ a ^ 2 := hqa.ne'
  have h₂ : q ≠ b * c := (h.hbc.trans hqa).ne'
  have hβ : 0 ≤ c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2) :=
    not_lt.1 fun hlt => absurd ((coeff_neg_iff h hqa).1 hlt) (not_lt.2 hq)
  have hx := h.hx
  have hy1 : 1 < q / a ^ 2 := (one_lt_div h.ha2).2 hqa
  have hxy : b * c / a ^ 2 ≤ q / a ^ 2 := by linarith [h.hx1]
  have h01 := defectionGain_one (a := a) (b := b) (c := c) (q := q) h.ha.ne'
  have h00 := defectionGain_zero a b c q
  rw [defectionGain_eq h.ha.ne' h₁ h₂] at h01 h00
  rw [defectionGain_eq h.ha.ne' h₁ h₂, defectionGain_eq h.ha.ne' h₁ h₂]
  simp only [Real.rpow_natCast, Real.rpow_one, Real.rpow_zero] at h01 h00 ⊢
  set x := b * c / a ^ 2
  set y := q / a ^ 2
  set α := (q - c) / (q - b * c)
  set β := c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)
  have hca : 0 < (c - a) / a ^ 2 := div_pos (sub_pos.2 h.hac) h.ha2
  have hxj : x ^ j ≤ y ^ j := pow_le_pow_left₀ hx.le hxy j
  have hβy : 0 ≤ β * (y - 1) := mul_nonneg hβ (by linarith)
  have key : α * x ^ (j + 1) + β * y ^ (j + 1) - (α * x ^ j + β * y ^ j) =
      x ^ j * (α * (x - 1) + β * (y - 1)) + β * (y - 1) * (y ^ j - x ^ j) := by ring
  have hsum : α * (x - 1) + β * (y - 1) = (c - a) / a ^ 2 := by linarith
  have : 0 < x ^ j * (α * (x - 1) + β * (y - 1)) := by
    rw [hsum]
    exact mul_pos (pow_pos hx j) hca
  have : 0 ≤ β * (y - 1) * (y ^ j - x ^ j) := mul_nonneg hβy (by linarith)
  linarith

-- Away from `a²`, `bc` and `c`, a critical point of the gain is the switch point.
private theorem eq_optimalSwitchPoint {a b c q t : ℝ} (h : Hyp a b c) (hq : 0 < q)
    (h₁ : q ≠ a ^ 2) (h₂ : q ≠ b * c) (h₃ : q ≠ c) (ht : deriv (defectionGain a b c q) t = 0) :
    t = optimalSwitchPoint a b c q := by
  have hx := h.hx
  have hy : 0 < q / a ^ 2 := div_pos hq h.ha2
  rw [(hasDerivAt_defectionGain h.ha.ne' hx hy h₁ h₂ t).deriv] at ht
  have hlx : Real.log (b * c / a ^ 2) ≠ 0 := (Real.log_neg hx h.hx1).ne
  have hs1 : q - a ^ 2 ≠ 0 := sub_ne_zero.2 h₁
  have hs2 : q - b * c ≠ 0 := sub_ne_zero.2 h₂
  have hs3 : q - c ≠ 0 := sub_ne_zero.2 h₃
  have hP : (q - c) / (q - b * c) * Real.log (b * c / a ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hs3 hs2) hlx
  have hbcq : 0 < b * c / q := div_pos h.hbc0 hq
  have ha2 := h.ha2.ne'
  have ha0 := h.ha.ne'
  have hq0 := hq.ne'
  have hR : (b * c / q) ^ t = (a * (1 - a) * (q - b * c) / ((q - c) * (q - a ^ 2)) -
      c * (1 - b) / (q - c)) * Real.log (q / a ^ 2) / Real.log (b * c / a ^ 2) := by
    have hdiv : b * c / q = (b * c / a ^ 2) / (q / a ^ 2) := by
      field_simp
    rw [hdiv, Real.div_rpow hx.le hy.le]
    have hyt : 0 < (q / a ^ 2) ^ t := Real.rpow_pos_of_pos hy t
    rw [div_eq_iff hyt.ne']
    have hRQ : (a * (1 - a) * (q - b * c) / ((q - c) * (q - a ^ 2)) - c * (1 - b) / (q - c)) *
        Real.log (q / a ^ 2) / Real.log (b * c / a ^ 2) =
        -((c * (1 - b) / (q - b * c) - a * (1 - a) / (q - a ^ 2)) * Real.log (q / a ^ 2)) /
          ((q - c) / (q - b * c) * Real.log (b * c / a ^ 2)) := by
      field_simp
      ring
    rw [hRQ, div_mul_eq_mul_div, eq_div_iff hP]
    linarith
  have hlog : Real.log (b * c / q) ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.1 h0 with h0 | h0 | h0
    · exact hbcq.ne' h0
    · exact h₂ (by field_simp at h0; linarith)
    · linarith
  unfold optimalSwitchPoint
  rw [← hR, Real.log_rpow hbcq, mul_div_assoc, div_self hlog, mul_one]

/-! ### Dependence on loner survival -/

private theorem continuous_step (a b c : ℝ) (j : ℕ) :
    Continuous fun q : ℝ =>
      defectionGain a b c q ((j + 1 : ℕ) : ℝ) - defectionGain a b c q (j : ℝ) := by
  simp only [defectionGain_succ_sub]
  fun_prop

/-! ### The theorem -/

/-- **Optimal end-game defections and the loner cutoff.** In the iterated survival game,
assume `c > a > d > b`, `a > (b+c)/2`, `0 < b`, `c < 1`, and the source's strictly interior
survival probabilities. Then `bc < a²` (Eq. (18)), and the cutoff is strictly between `a²` and
`a`. For every loner survival probability `q ∈ (0, 1)`: defecting in the last `j` of `n` rounds
changes the survival probability by `A(S_j; S₀) - A(S₀; S₀) = a^(2n) · defectionGain a b c q j`;
for `q ≠ a², bc` and `t ≥ 0`, `defectionGain a b c q t = (q - c)/(q - bc) · (bc/a²)^t +
(c(1 - b)/(q - bc) - a(1 - a)/(q - a²)) · (q/a²)^t - (q - a)/(q - a²)` (Eq. (19)); one final
defection in a game of `n ≥ 1` rounds changes it by `a^(2(n-1)) · (c - a) > 0`; and the gain is
differentiable with at most one critical point on `[0, ∞)`.

Below the cutoff, an integer optimum `J q ≥ 1` works for every game length, truncated to
that length. It is nondecreasing in loner survival, tends to one as loner survival
approaches zero from above, and diverges as it approaches the cutoff from below.
A positive real maximizer exists even at `q = a²` and `q = bc`; away also from `q = c`,
it is the logarithmic switch point. The integer optimum is its floor or ceiling, and in a
game longer than this point every best reply is its floor or ceiling; if the game ends before
this point, full defection is optimal. At or above the cutoff,
the payoff strictly increases over feasible indices and full defection is optimal.
Integer ties are allowed; limits refer to the horizon-independent optimum, not a
fixed finite game. `0 < b`, `c < 1`, and the strict payoff ordering put the four paired
survival probabilities in `(0,1)`; each quantified loner probability is also in `(0,1)`.

It is stronger than the planned page "Optimal number of end-game defections and the loner
cutoff": it also asserts that the gain is differentiable and has at most one critical point on
`[0, ∞)`, where the page and the source say only that its slope changes sign at most once,
and it also covers the case `q = bc`, which the source does not treat.

Source: O. Salagnac and J. Wakeley, "The consequences of switching strategies in a
two-player iterated survival game", Journal of Mathematical Biology 82 (2021),
Article 17, Sect. 3, Eqs. (15)–(26) and Appendix 1,
https://doi.org/10.1007/s00285-021-01569-3. The payoff is the one in
`Domains.Biology.Ecology.IteratedSurvivalGame.survivalProb_closed_form`. -/
theorem optimal_defections_and_loner_cutoff (a b c d : unitInterval)
    (hb : 0 < (b : ℝ)) (hc : (c : ℝ) < 1)
    (hbd : (b : ℝ) < d) (hda : (d : ℝ) < a) (hac : (a : ℝ) < c)
    (hcooperation : ((b : ℝ) + c) / 2 < a) :
    (b : ℝ) * c < (a : ℝ) ^ 2 ∧
    ((a : ℝ) ^ 2 < lonerCutoff a b c ∧ lonerCutoff a b c < a) ∧
    (∀ q : unitInterval, 0 < (q : ℝ) → (q : ℝ) < 1 →
      (∀ n j : ℕ, j ≤ n →
        survivalProb a b c d q n j 0 - survivalProb a b c d q n 0 0 =
          (a : ℝ) ^ (2 * n) * defectionGain a b c q j) ∧
      ((q : ℝ) ≠ (a : ℝ) ^ 2 → (q : ℝ) ≠ (b : ℝ) * c →
        ∀ t : ℝ, 0 ≤ t →
          defectionGain a b c q t =
            ((q : ℝ) - c) / (q - (b : ℝ) * c) * ((b : ℝ) * c / (a : ℝ) ^ 2) ^ t +
            ((c : ℝ) * (1 - b) / (q - (b : ℝ) * c) -
              (a : ℝ) * (1 - a) / (q - (a : ℝ) ^ 2)) *
                ((q : ℝ) / (a : ℝ) ^ 2) ^ t -
            ((q : ℝ) - a) / (q - (a : ℝ) ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        survivalProb a b c d q n 1 0 - survivalProb a b c d q n 0 0 =
          (a : ℝ) ^ (2 * (n - 1)) * ((c : ℝ) - a) ∧
        0 < survivalProb a b c d q n 1 0 - survivalProb a b c d q n 0 0) ∧
      Differentiable ℝ (defectionGain a b c q) ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        deriv (defectionGain a b c q) u = 0 →
        deriv (defectionGain a b c q) v = 0 → u = v)) ∧
    (∃ J : unitInterval → ℕ,
      (∀ q : unitInterval, 0 < (q : ℝ) → (q : ℝ) < lonerCutoff a b c →
        1 ≤ J q ∧
        (∀ n : ℕ, BestReply a b c d q n (min (J q) n)) ∧
        ∃ t : ℝ, 0 < t ∧ IsMaxOn (defectionGain a b c q) (Set.Ici 0) t ∧
          ((q : ℝ) ≠ (a : ℝ) ^ 2 → (q : ℝ) ≠ (b : ℝ) * c → (q : ℝ) ≠ c →
            t = optimalSwitchPoint a b c q) ∧
          (J q = ⌊t⌋₊ ∨ J q = ⌈t⌉₊) ∧
          (∀ n : ℕ, t < n → BestReply a b c d q n (J q)) ∧
          (∀ n : ℕ, (n : ℝ) ≤ t → BestReply a b c d q n n) ∧
          (∀ n k : ℕ, t < n → BestReply a b c d q n k →
            k = ⌊t⌋₊ ∨ k = ⌈t⌉₊)) ∧
      MonotoneOn J {q | 0 < (q : ℝ) ∧ (q : ℝ) < lonerCutoff a b c} ∧
      Tendsto (fun q : unitInterval => (J q : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto J
        (comap (fun q : unitInterval => (q : ℝ))
          (nhdsWithin (lonerCutoff a b c) (Set.Iio (lonerCutoff a b c)))) atTop) ∧
    (∀ q : unitInterval, lonerCutoff a b c ≤ (q : ℝ) → (q : ℝ) < 1 →
      ∀ n : ℕ,
        StrictMonoOn (fun j => survivalProb a b c d q n j 0) (Set.Icc 0 n) ∧
        BestReply a b c d q n n) := by
  have h : Hyp a b c := ⟨hb, hbd.trans hda, hac, hc, hcooperation⟩
  have ha : (0 : ℝ) < a := h.ha
  have hg01 : ∀ q : ℝ, defectionGain a b c q ((0 : ℕ) : ℝ) <
      defectionGain a b c q ((0 + 1 : ℕ) : ℝ) := fun q => by
    rw [zero_add, Nat.cast_zero, Nat.cast_one, defectionGain_zero, defectionGain_one ha.ne']
    exact div_pos (sub_pos.2 hac) h.ha2
  have hunimodal : ∀ q : ℝ, 0 < q → q < lonerCutoff a b c → ∃ t, 0 < t ∧
      IsMaxOn (defectionGain a b c q) (Set.Ici 0) t ∧
      StrictMonoOn (defectionGain a b c q) (Set.Icc 0 t) ∧
      StrictAntiOn (defectionGain a b c q) (Set.Ici t) ∧
      deriv (defectionGain a b c q) t = 0 := fun q hq hqc =>
    exists_unimodal (differentiable_defectionGain h hq)
      (by simpa using hg01 q) (eventually_lt_defectionGain_one h hq hqc)
      (fun u v _ _ hu hv => deriv_defectionGain_unique h hq hu hv)
  have hco0 : 0 < lonerCutoff a b c := h.ha2.trans h.lonerCutoff_gt
  refine ⟨h.hbc, ⟨h.lonerCutoff_gt, h.lonerCutoff_lt⟩, ?_, ?_, ?_⟩
  · intro q hq0 hq1
    refine ⟨fun n j hj => survivalProb_sub_zero a b c d q ha.ne' hj,
      fun h₁ h₂ t _ => defectionGain_eq ha.ne' h₁ h₂ t, fun n hn => ?_,
      differentiable_defectionGain h hq0,
      fun u v _ _ hu hv => deriv_defectionGain_unique h hq0 hu hv⟩
    have e := survivalProb_sub_zero a b c d q ha.ne' hn
    rw [Nat.cast_one, defectionGain_one ha.ne'] at e
    have e' : (a : ℝ) ^ (2 * n) * (((c : ℝ) - a) / (a : ℝ) ^ 2) =
        (a : ℝ) ^ (2 * (n - 1)) * ((c : ℝ) - a) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      field_simp
    rw [e, e']
    exact ⟨rfl, mul_pos (pow_pos ha _) (sub_pos.2 hac)⟩
  · refine ⟨fun q => optimum a b c q, ?_, ?_, ?_, ?_⟩
    · intro q hq0 hqc
      obtain ⟨t, ht0, hmax, hinc, hdec, hd⟩ := hunimodal q hq0 hqc
      obtain ⟨-, hJ1, hJt, hmono, hglob⟩ := optimum_props ht0 hinc hdec (hg01 q)
      refine ⟨hJ1, fun n => ?_, t, ht0, hmax,
        fun h₁ h₂ h₃ => eq_optimalSwitchPoint h hq0 h₁ h₂ h₃ hd, hJt, ?_, ?_, ?_⟩
      · rw [bestReply_iff a b c d q ha]
        refine ⟨min_le_right _ _, fun k hk => ?_⟩
        rcases le_total (optimum a b c q) n with hJn | hnJ
        · rw [min_eq_left hJn]
          exact hglob k
        · rw [min_eq_right hnJ]
          exact hmono k n hk hnJ
      · intro n hn
        rw [bestReply_iff a b c d q ha]
        refine ⟨?_, fun k _ => hglob k⟩
        dsimp only
        have hcn : ⌈t⌉₊ ≤ n := Nat.ceil_le.2 hn.le
        rcases hJt with h' | h'
        · rw [h']
          exact (Nat.floor_le_ceil t).trans hcn
        · rw [h']
          exact hcn
      · intro n hn
        rw [bestReply_iff a b c d q ha]
        refine ⟨le_rfl, fun k hk => ?_⟩
        have hkn : (k : ℝ) ≤ n := Nat.cast_le.2 hk
        exact hinc.monotoneOn ⟨Nat.cast_nonneg k, hkn.trans hn⟩ ⟨Nat.cast_nonneg n, hn⟩ hkn
      · intro n k hn hk
        rw [bestReply_iff a b c d q ha] at hk
        obtain ⟨hkn, hkmax⟩ := hk
        have hfl : ⌊t⌋₊ ≤ k := by
          by_contra hlt
          rw [not_le] at hlt
          have hk1t : ((k + 1 : ℕ) : ℝ) ≤ t :=
            (show ((k + 1 : ℕ) : ℝ) ≤ ⌊t⌋₊ by exact_mod_cast hlt).trans (Nat.floor_le ht0.le)
          have hlt' := hinc ⟨Nat.cast_nonneg k, le_trans (by push_cast; linarith) hk1t⟩
            ⟨Nat.cast_nonneg _, hk1t⟩ (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
          have hk1n : k + 1 ≤ n := by
            have : ((k + 1 : ℕ) : ℝ) < n := hk1t.trans_lt hn
            exact_mod_cast this.le
          have := hkmax (k + 1) hk1n
          linarith
        have hce : k ≤ ⌈t⌉₊ := by
          by_contra hlt
          rw [not_le] at hlt
          have htk : t ≤ ((k - 1 : ℕ) : ℝ) :=
            (Nat.le_ceil t).trans (by exact_mod_cast (show ⌈t⌉₊ ≤ k - 1 by omega))
          have h2 := hdec htk (htk.trans (by exact_mod_cast Nat.sub_le k 1 :
            ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ))) (by exact_mod_cast (show k - 1 < k by omega) :
              ((k - 1 : ℕ) : ℝ) < (k : ℝ))
          have := hkmax (k - 1) (by omega)
          linarith
        have := Nat.ceil_le_floor_add_one t
        omega
    · intro q hq q' hq' hqq
      obtain ⟨hq0, hqc⟩ := hq
      obtain ⟨hq0', hqc'⟩ := hq'
      rcases hqq.eq_or_lt with heq | hlt
      · rw [heq]
      have hlt' : (q : ℝ) < q' := hlt
      obtain ⟨t, ht0, -, hinc, hdec, -⟩ := hunimodal q hq0 hqc
      obtain ⟨hE, -⟩ := optimum_props ht0 hinc hdec (hg01 q)
      obtain ⟨⟨-, -⟩, hJmin⟩ := optimum_spec hE
      obtain ⟨t', ht0', -, hinc', hdec', -⟩ := hunimodal q' hq0' hqc'
      obtain ⟨hE', -⟩ := optimum_props ht0' hinc' hdec' (hg01 q')
      obtain ⟨⟨hJ1', hJd'⟩, -⟩ := optimum_spec hE'
      by_contra hcon
      rw [not_le] at hcon
      have h0 : 0 ≤ defectionGain a b c q ((optimum a b c q' + 1 : ℕ) : ℝ) -
          defectionGain a b c q (optimum a b c q' : ℝ) := by
        by_contra hneg
        rw [not_le] at hneg
        exact hJmin _ hcon ⟨hJ1', by linarith⟩
      have := step_pos_of_nonneg h hq0 hlt' hJ1' h0
      linarith
    · -- near zero, the optimum is one defection
      have hval : defectionGain a b c 0 ((1 + 1 : ℕ) : ℝ) - defectionGain a b c 0 ((1 : ℕ) : ℝ) <
          0 := by
        rw [defectionGain_succ_sub]
        simp only [zero_div, pow_one, range_one, sum_singleton, pow_zero, Nat.sub_self,
          mul_one, mul_zero, zero_sub]
        have hx := h.hx
        have hx1 := h.hx1
        have hC₁ : 0 < c * (1 - b) / (a : ℝ) ^ 2 :=
          div_pos (mul_pos h.hc (sub_pos.2 (h.hba.trans h.ha1))) h.ha2
        nlinarith
      have hT : Tendsto (fun q : unitInterval => (q : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        (continuous_subtype_val.tendsto' (0 : unitInterval) 0 rfl).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ q : unitInterval in 𝓝[>] 0,
          (defectionGain a b c q ((1 + 1 : ℕ) : ℝ) - defectionGain a b c q ((1 : ℕ) : ℝ) < 0 ∧
            (q : ℝ) < lonerCutoff a b c) ∧ 0 < q :=
        ((((continuous_step a b c 1).tendsto 0).comp hT).eventually_lt_const hval |>.and
          (hT.eventually_lt_const hco0)).and self_mem_nhdsWithin
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with q hq
      obtain ⟨⟨hΔ, hqc⟩, hq0⟩ := hq
      have hq0' : (0 : ℝ) < q := hq0
      obtain ⟨t, ht0, -, hinc, hdec, -⟩ := hunimodal q hq0' hqc
      obtain ⟨hE, hJ1, -⟩ := optimum_props ht0 hinc hdec (hg01 q)
      obtain ⟨-, hJmin⟩ := optimum_spec hE
      have hJ : optimum a b c q = 1 := by
        by_contra hne
        exact hJmin 1 (by omega) ⟨le_rfl, by linarith⟩
      simp only [hJ, Nat.cast_one]
    · -- near the cutoff, the optimum grows without bound
      rw [tendsto_atTop]
      intro N
      have hstep : ∀ j ∈ range N, ∀ᶠ r in 𝓝 (lonerCutoff a b c),
          0 < defectionGain a b c r ((j + 1 : ℕ) : ℝ) - defectionGain a b c r (j : ℝ) :=
        fun j _ => ((continuous_step a b c j).tendsto _).eventually_const_lt
          (sub_pos.2 (step_pos_of_le h le_rfl j))
      have hall : ∀ᶠ r in 𝓝[<] (lonerCutoff a b c), (0 < r ∧ r < lonerCutoff a b c) ∧
          ∀ j ∈ range N,
            0 < defectionGain a b c r ((j + 1 : ℕ) : ℝ) - defectionGain a b c r (j : ℝ) :=
        ((((tendsto_id (x := 𝓝 (lonerCutoff a b c))).eventually_const_lt hco0).filter_mono
          nhdsWithin_le_nhds).and self_mem_nhdsWithin).and
          (((Finset.eventually_all _).2 hstep).filter_mono nhdsWithin_le_nhds)
      refine (hall.comap _).mono fun q hq => ?_
      obtain ⟨⟨hq0, hqc⟩, hpos⟩ := hq
      obtain ⟨t, ht0, -, hinc, hdec, -⟩ := hunimodal q hq0 hqc
      obtain ⟨hE, -⟩ := optimum_props ht0 hinc hdec (hg01 q)
      obtain ⟨⟨-, hJd⟩, -⟩ := optimum_spec hE
      by_contra hlt
      rw [not_le] at hlt
      have := hpos _ (mem_range.2 hlt)
      linarith
  · intro q hq _ n
    have hsm : ∀ k m : ℕ, k < m → defectionGain a b c q k < defectionGain a b c q m := by
      intro k m hkm
      induction m, hkm using Nat.le_induction with
      | base => exact step_pos_of_le h hq k
      | succ m hkm ih => exact ih.trans (step_pos_of_le h hq m)
    refine ⟨fun k hk m hm hkm => ?_, ?_⟩
    · have e1 := survivalProb_sub_zero a b c d q ha.ne' hk.2
      have e2 := survivalProb_sub_zero a b c d q ha.ne' hm.2
      have := mul_lt_mul_of_pos_left (hsm k m hkm) (pow_pos ha (2 * n))
      simp only
      linarith
    · rw [bestReply_iff a b c d q ha]
      refine ⟨le_rfl, fun k hk => ?_⟩
      rcases hk.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hsm k n hlt).le

end Domains.Biology.Ecology.OptimalEndGameDefections
