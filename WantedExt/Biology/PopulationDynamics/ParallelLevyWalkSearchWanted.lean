/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ParallelLevyWalkSearch

/-!
# Spatial hitting estimates for parallel Lévy walks

The spatial estimates are separated from the independent repetition argument. Bounds for all
finite deadlines with a common upper constant also bound the probability of an eventual hit
(the increasing union of those events). Superpolynomially small miss probability means that
for every fixed `A > 0` it is eventually at most `exp (-A log ℓ)`, with the time constant fixed
*before* `A`. Optimality is the exponent localization of Corollary 4.2(b,c), not an exact
minimizer of the realized hitting time.
-/

@[expose] public section

open Filter ParallelLevyWalk

namespace ParallelLevyWalk

local notation "Shell" => fun (n : ℕ) (z : ℤ × ℤ) =>
  Int.natAbs (Prod.fst z) + Int.natAbs (Prod.snd z) = n

local macro "Lower" : term => `(fun (a : ℝ) (time denom : ℕ → ℝ) =>
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ z, Shell n z →
    c / denom n ≤ hitBy a z ⌊C * time n⌋₊)

local macro "Early" : term => `(fun (a : ℝ) (time : ℕ → ℝ) (bound : ℕ → ℕ → ℝ) =>
  ∀ B > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ z, Shell n z → ∀ t : ℕ,
    n ≤ t → (t : ℝ) ≤ B * time n → hitBy a z t ≤ C * bound n t)

local macro "Ever" : term => `(fun (a : ℝ) (bound : ℕ → ℝ) =>
  ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ z, Shell n z → ∀ t : ℕ, hitBy a z t ≤ C * bound n)

local macro "Fast" : term => `(fun (a : ℝ) (k : ℕ → ℕ) (time : ℕ → ℝ) =>
  ∃ C > (0 : ℝ), ∀ A > (0 : ℝ), ∀ᶠ n in atTop, ∀ z, Shell n z →
    parallelMiss a z ⌊C * time n⌋₊ (k n) ≤ Real.exp (-(A * Real.log n)))

local macro "Dominates" : term => `(fun (k : ℕ → ℕ) (scale : ℕ → ℝ) =>
  ∀ B > (0 : ℝ), ∀ᶠ n in atTop, B * scale n ≤ k n)

local notation "Admissible" => fun (n k : ℕ) =>
  Real.log n ^ 6 ≤ (k : ℝ) ∧ (k : ℝ) ≤ n * Real.log n ^ 4

local notation "balance" => fun (n k : ℕ) => 3 - Real.log k / Real.log n

/-- **Superdiffusive single walker.** Fix `2 < a < 3`. Uniformly over targets at Manhattan
radius `ℓ → ∞`, hit probability is at least `c/(ℓ^(3-a) log² ℓ)` by `C ℓ^(a-1)` steps,
is `O(t²/ℓ^(a+1))` for `ℓ ≤ t = O(ℓ^(a-1))`, and is `O(log ℓ/ℓ^(3-a))` even with no
deadline. The constants may depend on the fixed exponent, not on the target.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.1. -/
theorem_wanted superdiffusive_single (a : ℝ) (ha : 2 < a) (ha' : a < 3) :
    Lower a (fun n => (n : ℝ) ^ (a - 1)) (fun n => (n : ℝ) ^ (3 - a) * Real.log n ^ 2) ∧
    Early a (fun n => (n : ℝ) ^ (a - 1)) (fun n t => (t : ℝ) ^ 2 / (n : ℝ) ^ (a + 1)) ∧
    Ever a (fun n => Real.log n / (n : ℝ) ^ (3 - a))

/-- **Superdiffusive parallel amplification.** Fix `2 < a < 3`. At every sufficiently large
radius `ℓ`, uniformly over its targets and all natural team sizes `k`, the miss probability
by `C ℓ^(a-1)` steps is at most `exp(-k c/(ℓ^(3-a) log² ℓ))`, for positive constants `C,c`.
The independence argument is supplied relative to the single-walk spatial lower bound.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Cor. 1.4. -/
theorem_wanted superdiffusive_parallel (a : ℝ) (ha : 2 < a) (ha' : a < 3) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ z, Shell n z → ∀ k : ℕ,
      parallelMiss a z ⌊C * (n : ℝ) ^ (a - 1)⌋₊ k ≤
        Real.exp (-(k * (c / ((n : ℝ) ^ (3 - a) * Real.log n ^ 2)))) := by
  obtain ⟨C, hC, c, hc, h⟩ := (❰superdiffusive_single❱ a ha ha').1
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [h] with n hn
  intro z hz k
  exact parallelMiss_le_of_hitBy_ge a z _ k (hn z hz)

/-- **Diffusive single walker.** Fix real `a ≥ 3`. Uniformly over targets at Manhattan radius
`ℓ → ∞`, the hit probability is at least `c/log⁴ ℓ` by `C ℓ² log² ℓ` steps, and is
`O(t² log ℓ/ℓ⁴)` for `ℓ ≤ t = O(ℓ²)`. All walks start at zero.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.2. -/
theorem_wanted diffusive_single (a : ℝ) (ha : 3 ≤ a) :
    Lower a (fun n => (n : ℝ) ^ 2 * Real.log n ^ 2) (fun n => Real.log n ^ 4) ∧
    Early a (fun n => (n : ℝ) ^ 2) (fun n t => (t : ℝ) ^ 2 * Real.log n / (n : ℝ) ^ 4)

/-- **Ballistic single walker.** Fix `1 < a ≤ 2`. Uniformly over lattice targets at Manhattan
radius `ℓ → ∞`, a walker starting at zero hits by `C ℓ` steps with probability at least
`c/(ℓ log ℓ)`, and ever hits with probability `O(log² ℓ/ℓ)`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.3. -/
theorem_wanted ballistic_single (a : ℝ) (ha : 1 < a) (ha' : a ≤ 2) :
    Lower a (fun n => n) (fun n => n * Real.log n) ∧ Ever a (fun n => Real.log n ^ 2 / n)

/-- **Critical exponent three.** Uniformly over targets at Manhattan radius `ℓ → ∞`, a single
walk from zero with exponent exactly three hits by `C ℓ²` steps with probability `≥ c/log⁴ ℓ`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 4.3(a). -/
theorem_wanted critical_single : Lower 3 (fun n => (n : ℝ) ^ 2) (fun n => Real.log n ^ 4)

/-- **Parallel critical exponent three.** If `k(ℓ) = ω(log⁵ ℓ)`, then for every `A > 0`,
eventually, uniformly in the target of Manhattan radius `ℓ`, the miss probability of `k(ℓ)`
independent exponent-three walks by `C ℓ²` is at most `exp(-A log ℓ)`, with a fixed `C > 0`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.5(b). -/
theorem_wanted critical_parallel (k : ℕ → ℕ) (hk : Dominates k (fun n => Real.log n ^ 5)) :
    Fast 3 k (fun n => (n : ℝ) ^ 2) := (❰critical_single❱).elim fun C ⟨hC, c, hc, h⟩ => by
  refine ⟨C, hC, parallel_overwhelming_of_single (fun _ => 3) (fun n => Real.log n ^ 4)
    _ k hc ?_ h ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact pow_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _
  · simpa only [← pow_succ] using hk

/-- **Parallel critical exponent two.** If `k(ℓ) = ω(ℓ log² ℓ)`, then for every `A > 0`,
eventually, uniformly in the target of Manhattan radius `ℓ`, the miss probability of `k(ℓ)`
independent exponent-two walks by `C ℓ` is at most `exp(-A log ℓ)`, with a fixed `C > 0`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.5(c). -/
theorem_wanted ballistic_parallel (k : ℕ → ℕ) (hk : Dominates k (fun n => n * Real.log n ^ 2)) :
    Fast 2 k (fun n => n) := by
  obtain ⟨C, hC, c, hc, h⟩ := (❰ballistic_single❱ 2 (by norm_num) le_rfl).1
  refine ⟨C, hC, parallel_overwhelming_of_single (fun _ => 2) (fun n => n * Real.log n)
    _ k hc ?_ h ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact mul_pos (by exact_mod_cast (show 0 < n by omega))
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  · simpa only [mul_assoc, sq] using hk

/-- **Uniform one-walk spatial estimate near the tuned exponent.** At every sufficiently large
radius `ℓ`, write `L = log ℓ` and take any real scale `L⁶ ≤ s ≤ ℓ L⁴`. At every exponent in
`[a₀,a₀+1/L]`, where `a₀ = 3-log s/L+5 log L/L`, the one-walk success probability for
every target at that radius is at least `c L (log L)²/s` by `C ℓ² L⁶/s` steps or later.
The positive constants are uniform. In Theorem 4.1(a), `μ ≤ L`, `ℓ^(a-1) ≤ e ℓ² L⁵/s`,
`ℓ^(3-a) ≤ s/L⁵` and `3-a ≥ (log L-1)/L`; these give the displayed window estimate.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Theorem 4.1(a), §4.5 and Lemma 7.2; the common window uses the weaker denominator `L²`. -/
theorem_wanted window_single : ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
    ∀ s : ℝ, Real.log n ^ 6 ≤ s → s ≤ n * Real.log n ^ 4 → ∀ a ∈ Set.Icc (tunedExponent n s)
      (tunedExponent n s + 1 / Real.log n), ∀ z, Shell n z → ∀ t : ℕ,
      ⌊C * ((n : ℝ) ^ 2 * Real.log n ^ 6 / s)⌋₊ ≤ t →
      c * Real.log n * Real.log (Real.log n) ^ 2 / s ≤ hitBy a z t

private theorem eventually_loglog_sq (c A : ℝ) (hc : 0 < c) :
    ∀ᶠ (n : ℕ) in atTop, A ≤ c * Real.log (Real.log n) ^ 2 := by
  have h := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_ge_atTop (max 1 (A / c))] with n hn
  change max 1 (A / c) ≤ Real.log (Real.log n) at hn
  have h₁ := (le_max_left 1 (A / c)).trans hn
  have h₂ := (div_le_iff₀ hc).mp ((le_max_right 1 (A / c)).trans hn)
  nlinarith [mul_nonneg ((sub_nonneg.mpr h₁))
    (mul_nonneg hc.le (zero_le_one.trans h₁))]

/-- **Tuned parallel search.** For all sufficiently large Manhattan radii `ℓ`, every target
there and every integer `log⁶ ℓ ≤ k ≤ ℓ log⁴ ℓ`, take the common exponent
`3 - log k/log ℓ + 5 log(log ℓ)/log ℓ`. For a fixed positive `C` and each `A > 0` the
miss probability by `C ℓ² log⁶ ℓ/k` is eventually at most `exp(-A log ℓ)`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.5(a). -/
theorem_wanted tuned_parallel : ∃ C > (0 : ℝ), ∀ A > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ k : ℕ, Admissible n k → ∀ z, Shell n z →
      parallelMiss (tunedExponent n k) z ⌊C * ((n : ℝ) ^ 2 * Real.log n ^ 6 / k)⌋₊ k ≤
        Real.exp (-(A * Real.log n)) := (❰window_single❱).elim fun C ⟨hC, c, hc, h⟩ => by
  refine ⟨C, hC, fun A _ => ?_⟩
  filter_upwards [h, eventually_loglog_sq c A hc, eventually_ge_atTop 2] with n hn hA h₂
  intro k hk z hz
  have hL := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : 1 < (n : ℝ))
  have hkpos := (pow_pos hL 6).trans_le hk.1
  have hhit := hn k hk.1 hk.2 _ ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩ z hz _ le_rfl
  refine (parallelMiss_le_of_hitBy_ge _ _ _ k hhit).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  calc A * Real.log n ≤ (c * Real.log (Real.log n) ^ 2) * Real.log n :=
         mul_le_mul_of_nonneg_right hA hL.le
       _ = _ := by field_simp; ring

/-- **Localization above the lower cutoff.** For `log⁶ ℓ ≤ k ≤ ℓ log⁴ ℓ`, put
`b = 3 - log k/log ℓ`. Uniformly for `max(2,b-4 log(log ℓ)/log ℓ) < a < 3` and targets
of Manhattan radius `ℓ`, the probability of a hit by `(ℓ²/k) ℓ^((a-b)/2)/log⁴ ℓ` tends
to zero as `ℓ → ∞`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Cor. 4.2(b). -/
theorem_wanted above_cutoff_early : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k : ℕ,
    Admissible n k → ∀ a : ℝ, max 2 (balance n k - 4 * Real.log (Real.log n) / Real.log n) < a →
    a < 3 → ∀ z, Shell n z →
      1 - parallelMiss a z ⌊((n : ℝ) ^ 2 / k) * (n : ℝ) ^ ((a - balance n k) / 2) /
        Real.log n ^ 4⌋₊ k ≤ ε

/-- **Localization below balance.** For `log⁶ ℓ ≤ k ≤ ℓ log⁴ ℓ`, put `b = 3 - log k/log ℓ`.
Uniformly over `2 < a ≤ b` and targets of Manhattan radius `ℓ → ∞`, the probability of a hit
even without a deadline is `O(log² ℓ/ℓ^(b-a))` (equivalently the same bound for every deadline).

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Cor. 4.2(c). -/
theorem_wanted below_balance_ever : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ k : ℕ,
    Admissible n k → ∀ a : ℝ, 2 < a → a ≤ balance n k → ∀ z, Shell n z → ∀ t : ℕ,
      1 - parallelMiss a z t k ≤ C * (Real.log n ^ 2 / (n : ℝ) ^ (balance n k - a))

/-- **Independent uniform exponents.** Every walk independently samples one exponent uniformly
from `(2,3)` before starting from zero. For all `k ≥ log⁸ ℓ` and targets of Manhattan radius `ℓ`,
a fixed multiple of `(ℓ²/k) log⁷ ℓ + ℓ log³ ℓ` steps suffices with miss probability at most
`exp(-A log ℓ)` for each fixed `A > 0` and all sufficiently large `ℓ`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Thm. 1.6. -/
theorem_wanted random_parallel : ∃ C > (0 : ℝ), ∀ A > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
    ∀ k : ℕ, Real.log n ^ 8 ≤ (k : ℝ) → ∀ z, Shell n z →
      randomMiss z ⌊C * (((n : ℝ) ^ 2 / k) * Real.log n ^ 7 + n * Real.log n ^ 3)⌋₊ k ≤
        Real.exp (-(A * Real.log n)) := (❰window_single❱).elim fun C ⟨hC, c, hc, h⟩ => by
  refine ⟨C, hC, fun A _ => ?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_loglog_sq c A hc, eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 6, (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1]
    with n hn hA hn₂ h₆ hll
  intro k hk z hz
  let L := Real.log n
  change 6 ≤ L at h₆
  change 1 ≤ Real.log L at hll
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn₁
  have hL : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hk₀ := (pow_pos hL 8).trans_le hk
  have hsq : L ^ 2 ≤ n := by
    have he := Real.pow_div_factorial_le_exp hL.le 3
    change L ^ 3 / (6 : ℕ) ≤ Real.exp (Real.log n) at he
    rw [Real.exp_log hn₀] at he
    nlinarith [mul_nonneg (sub_nonneg.mpr h₆) (sq_nonneg L)]
  let s := min ((k : ℝ) / L) (n * L ^ 4)
  have hlow : L ^ 6 ≤ s := by
    apply le_min
    · apply (le_div_iff₀ hL).mpr
      calc L ^ 6 * L = L ^ 7 := by ring
           _ ≤ L ^ 8 := pow_le_pow_right₀ hL₁ (by decide)
           _ ≤ k := hk
    · calc L ^ 6 = L ^ 2 * L ^ 4 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hsq (by positivity)
  have hhigh : s ≤ n * L ^ 4 := min_le_right ..
  have hs := (pow_pos hL 6).trans_le hlow
  have hscale : s * L ≤ k := (le_div_iff₀ hL).mp (min_le_left ..)
  have htime : (n : ℝ) ^ 2 * L ^ 6 / s ≤ (n : ℝ) ^ 2 / k * L ^ 7 + n * L ^ 3 := by
    rcases le_total ((k : ℝ) / L) (n * L ^ 4) with hsmall | hlarge
    · rw [show s = (k : ℝ) / L from min_eq_left hsmall]
      calc (n : ℝ) ^ 2 * L ^ 6 / ((k : ℝ) / L) = (n : ℝ) ^ 2 / k * L ^ 7 := by
             field_simp
             <;> ring
           _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · rw [show s = n * L ^ 4 from min_eq_right hlarge]
      calc (n : ℝ) ^ 2 * L ^ 6 / (n * L ^ 4) = n * L ^ 2 := by field_simp; ring
           _ ≤ n * L ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (by decide)) hn₀.le
           _ ≤ _ := le_add_of_nonneg_left (by positivity)
  let u := tunedExponent n s
  let p := c * L * Real.log L ^ 2 / s
  have hu := tuned_window_endpoints hn₁ hll hlow hhigh
  have hmiss := randomMiss_le_of_interval z _ k hu.1 (le_add_of_nonneg_right (by positivity)) hu.2
    (fun a ha => hn s hlow hhigh a ⟨ha.1.le, ha.2.le⟩ z hz _
      (Nat.floor_mono (mul_le_mul_of_nonneg_left htime hC.le)))
  apply hmiss.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  change A * L ≤ (k : ℝ) * ((u + 1 / L - u) * p)
  rw [add_sub_cancel_left]
  have hp : 0 ≤ p := by dsimp [p]; positivity
  calc A * L ≤ (c * Real.log L ^ 2) * L := mul_le_mul_of_nonneg_right hA hL.le
       _ = (s * L) * (1 / L * p) := by dsimp [p]; field_simp; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)

end ParallelLevyWalk
