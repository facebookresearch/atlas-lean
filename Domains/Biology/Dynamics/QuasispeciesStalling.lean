/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Quasispecies
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Error threshold with stalling after mismatches

In Eigen's single-peak model a master sequence `X` of relative replication rate `r > 1` is copied
without error with probability `q = (1 - μ) ^ L`, for a per-site error rate `0 < μ < 1` and `L`
informative sites, and every erroneous copy is a mutant `Y` of rate `1`
(`MathlibExt.Biology.Dynamics.Quasispecies`). Rajamani et al. (2010) add a stalled state: an
erroneous copy is first an incomplete strand `Z`. Their reactions are `X → X + X` at rate `r q`,
`X → X + Z` at rate `r (1 - q)`, `Y → Y + Y` at rate `q` and `Y → Y + Z` at rate `1 - q`; a
stalled strand re-annealed to a template `X` or `Y` is completed into `Y` at rate `a`, and one
random unit is removed for each new unit. In the large-population limit the frequencies `x`,
`y`, `z` of `X`, `Y`, `Z` obey

  `ẋ = r q x - Φ x`,  `ẏ = q y + a x z + a y z - Φ y`,

  `ż = r (1 - q) x - a x z + (1 - q) y - a y z - Φ z`,  `Φ = r x + y`,

which keep `x + y + z = 1`. `HasPositiveMasterState r q a` says these equations have a
stationary state with `x > 0` on that simplex.

## Main results

* `errorThreshold_stalling`, for `r > 1` and `0 < μ < 1`:
  * the classical model keeps a positive master equilibrium iff `L < log r / (-log (1 - μ))`;
  * for `a > 0` and `0 < q ≤ 1`, a stationary state with `x > 0` exists iff
    `a / (r (a + 1) - 1) < q`;
  * with `q = (1 - μ) ^ L` and `a = 1 / (μ S)`, `S > 0`, that holds iff
    `L < log (r + μ S (r - 1)) / (-log (1 - μ))`;
  * the first-order thresholds `L* = log r / μ` and `L*_S = log (r + μ S (r - 1)) / μ` satisfy
    `L* ≤ L*_S` for `S ≥ 0`, with equality iff `S = 0`; `L*_S` is strictly increasing in `S ≥ 0`
    and in `r > 1`, and `L*_S ≤ log (r + S (r - 1)) / μ` for `S ≥ 0`.
* `errorThreshold_stalling_exp`, for `r > 1`, `μ > 0` and the exponential per-copy fidelity
  `q = exp (-μ L)`: the classical model keeps a positive master equilibrium iff `L < log r / μ`,
  and, with `a = 1 / (μ S)`, `S > 0`, a stationary state with `x > 0` exists iff
  `L < log (r + μ S (r - 1)) / μ`.

## Implementation notes

The source writes these equations for a master rate `r ≥ 1` and a perfect-copy probability `q`
(Supporting Information, p. S4) and a completion rate `a` (p. S6); `HasPositiveMasterState` takes
any real `r`, `q`, `a`.

The source derives the critical fidelity `q* = a / (r (a + 1) - 1)` by letting `x → 0` in its
stationary equations, "in the leading order in `x`" (Supporting Information, p. S7). The proof
here is exact. At a stationary state with `x > 0`, `Φ = r q`, so `y = r (q - x)` and
`z = 1 - x - y`, and the second equation becomes `g(x) = 0` for a concave quadratic `g`. Its
value at `x = q` is `a q (1 - q) ≥ 0`, and its value at `x = 0` is negative exactly when
`q > q*`. Then the intermediate value theorem gives a root in `(0, q)` (for `q < 1`; for `q = 1`
the state `x = 1` is stationary); otherwise concavity leaves no root in `(0, q]`. The third
equation follows from the first two and `x + y + z = 1`.

The source turns `q*` into a length with `q = (1 - μ) ^ L ≈ e^{-μ L}` (p. S5) and the
completion rate `a = 1 / (μ S)` (p. S10), with `S` the stalling factor. With the exact
`q = (1 - μ) ^ L` the threshold has `-log (1 - μ)` where the first-order `L*_S` has `μ`
(`Quasispecies.one_lt_mul_pow_iff`). The first-order thresholds `L*` and `L*_S` are stated as
explicit functions.

## References

* S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak and
  I. A. Chen, *Effect of stalling after mismatches on the error catastrophe in nonenzymatic
  nucleic acid replication*, J. Am. Chem. Soc. 132 (2010), 5880–5885,
  <https://doi.org/10.1021/ja100780p>: Introduction; Results, "Modified Error Threshold
  Including the Effect of Stalling after Mutation"; Supporting Information, pp. S4–S8 and S10.
-/

@[expose] public section

open Real Set
open MathlibExt.Biology.Dynamics.Quasispecies

namespace Domains.Biology.Dynamics.QuasispeciesStalling

/-- **Positive-master stationary state of the stalling equations.** For real numbers `r`, `q` and
`a`, `HasPositiveMasterState r q a` holds when the equations `ẋ = r q x - Φ x`,
`ẏ = q y + a x z + a y z - Φ y` and `ż = r (1 - q) x - a x z + (1 - q) y - a y z - Φ z`, with
`Φ = r x + y`, have a stationary state `(x, y, z)` with `x > 0`, `y ≥ 0`, `z ≥ 0` and
`x + y + z = 1`.

Source: introduced here, for the stationary equations of S. Rajamani et al., J. Am. Chem. Soc.
132 (2010), 5880–5885 (Supporting Information, equations (9) and (10), p. S6), which are stated
there for a master rate `r ≥ 1` and a perfect-copy probability `q` (p. S4) and a completion rate
`a` (p. S6). -/
def HasPositiveMasterState (r q a : ℝ) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧
    r * q * x - (r * x + y) * x = 0 ∧
    q * y + a * x * z + a * y * z - (r * x + y) * y = 0 ∧
    r * (1 - q) * x - a * x * z + (1 - q) * y - a * y * z - (r * x + y) * z = 0

-- The stationary equation left once `Φ = r q`, `y = r (q - x)` and `z = 1 - x - y` are
-- substituted, as a function of `x`.
private noncomputable def gap (r q a x : ℝ) : ℝ :=
  a * (x + (r * q - r * x)) * (1 - r * q + (r - 1) * x) - (r - 1) * q * (r * q - r * x)

-- The gap is concave in `x`: on `[0, q]` it lies above its chord by `a (r - 1)² x (q - x)`.
private lemma mul_gap (r q a x : ℝ) :
    q * gap r q a x = (q - x) * (r * q * (a - q * (r * (a + 1) - 1))) +
      x * (a * q * (1 - q)) + a * (r - 1) ^ 2 * q * x * (q - x) := by
  unfold gap
  ring

-- For `r > 1`, `a > 0` and `0 < q ≤ 1`, a stationary state with `x > 0` exists exactly above
-- the critical fidelity `a / (r (a + 1) - 1)`.
private lemma hasPositiveMasterState_iff {r q a : ℝ} (hr : 1 < r) (ha : 0 < a) (hq0 : 0 < q)
    (hq1 : q ≤ 1) : HasPositiveMasterState r q a ↔ a / (r * (a + 1) - 1) < q := by
  have hden : 0 < r * (a + 1) - 1 := by nlinarith
  rw [div_lt_iff₀ hden]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hsum, h1, h2, -⟩
    have hΦ : r * x + y = r * q := by
      have h : x * (r * q - (r * x + y)) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hx.ne'
      · linarith
    have hy' : y = r * q - r * x := by linarith
    have hz' : z = 1 - r * q + (r - 1) * x := by linarith
    have hgap : gap r q a x = 0 := by
      unfold gap
      rw [← hy', ← hz']
      linear_combination h2 + y * hΦ
    refine lt_of_not_ge fun hcon => ?_
    have hxq : x ≤ q := by nlinarith
    have hq1' : q < 1 := by
      rcases hq1.lt_or_eq with h | h
      · exact h
      · subst h; nlinarith
    have key := mul_gap r q a x
    rw [hgap, mul_zero] at key
    have t1 : 0 ≤ (q - x) * (r * q * (a - q * (r * (a + 1) - 1))) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
    have t2 : 0 < x * (a * q * (1 - q)) := by
      have : 0 < 1 - q := by linarith
      positivity
    have t3 : 0 ≤ a * (r - 1) ^ 2 * q * x * (q - x) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  · intro h
    rcases hq1.lt_or_eq with hq1' | rfl
    · have hcont : ContinuousOn (gap r q a) (Icc 0 q) := by
        unfold gap
        fun_prop
      have hg0 : gap r q a 0 < 0 := by
        have : gap r q a 0 = r * q * (a - q * (r * (a + 1) - 1)) := by unfold gap; ring
        rw [this]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have hgq : 0 < gap r q a q := by
        have : gap r q a q = a * q * (1 - q) := by unfold gap; ring
        rw [this]
        have : 0 < 1 - q := by linarith
        positivity
      obtain ⟨x, ⟨hx0, hxq⟩, hgx⟩ := intermediate_value_Ioo hq0.le hcont ⟨hg0, hgq⟩
      have hy : 0 ≤ r * q - r * x := by nlinarith
      have hz : 0 ≤ 1 - r * q + (r - 1) * x := by
        refine le_of_not_gt fun hz => ?_
        have hgx' : a * (x + (r * q - r * x)) * (1 - r * q + (r - 1) * x) =
            (r - 1) * q * (r * q - r * x) := by unfold gap at hgx; linarith
        have : a * (x + (r * q - r * x)) * (1 - r * q + (r - 1) * x) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos ha (by linarith)) hz
        nlinarith
      refine ⟨x, r * q - r * x, 1 - r * q + (r - 1) * x, hx0, hy, hz, by ring, by ring,
        ?_, ?_⟩
      · unfold gap at hgx
        linear_combination hgx
      · unfold gap at hgx
        linear_combination -hgx
    · exact ⟨1, 0, 0, one_pos, le_rfl, le_rfl, by ring, by ring, by ring, by ring⟩

/-- **Error threshold with stalling after mismatches.** Let `r > 1` be the relative replication
rate of the master sequence and `0 < μ < 1` the per-site error rate, so that a copy of `L`
informative sites is error-free with probability `q = (1 - μ) ^ L`.

* In Eigen's model the interior equilibrium `masterEquilibrium r q` is positive iff
  `L < log r / (-log (1 - μ))`.
* For every `a > 0` and `0 < q ≤ 1`, the equations of `HasPositiveMasterState` have a
  stationary state with `x > 0` (`HasPositiveMasterState r q a`) iff `a / (r (a + 1) - 1) < q`.
* For a stalling factor `S > 0`, with `q = (1 - μ) ^ L` and `a = 1 / (μ S)`, such a stationary
  state exists iff `L < log (r + μ S (r - 1)) / (-log (1 - μ))`.
* Write `L* = log r / μ` and `L*_S = log (r + μ S (r - 1)) / μ`. For every `S ≥ 0`,
  `L* ≤ L*_S ≤ log (r + S (r - 1)) / μ`, and `L*_S = L*` iff `S = 0`. `L*_S` is strictly
  increasing in `S ≥ 0`, and, for each `S ≥ 0`, strictly increasing in `r > 1`.

The source's version: Rajamani et al. obtain the critical fidelity `q* = a / (r (a + 1) - 1)`
for their equations by letting `x → 0` "in the leading order in `x`" (Supporting Information,
equation (12), p. S7), set `a = 1 / (μ S)` (p. S10), and give "the maximum genome information
corresponding to the condition that [X] > 0 in the stationary state" as
`L_s* = ln[r + μ S (r - 1)] / μ`, "always greater than or equal to the original Eigen condition"
`L* = (ln r) / μ` (Results); they write `q = (1 - μ) ^ L ≈ e^{-μ L}` (equation (4), p. S5).

Source: S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak and
I. A. Chen, J. Am. Chem. Soc. 132 (2010), 5880–5885, read in PubMed Central (PMC2857888) with
its Supporting Information: Introduction; Results, "Modified Error Threshold Including the
Effect of Stalling after Mutation"; Supporting Information, equations (4) and (8)–(12),
pp. S5–S7, and p. S10. The exact condition on `q`, which the source has to leading order in
`x`, and the exact conditions in `L` are derived here, the latter with
`Quasispecies.masterEquilibrium_pos_iff` and `Quasispecies.one_lt_mul_pow_iff`. -/
theorem errorThreshold_stalling {r μ : ℝ} (hr : 1 < r) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (∀ L : ℕ, 0 < masterEquilibrium r ((1 - μ) ^ L) ↔ (L : ℝ) < log r / -log (1 - μ)) ∧
    (∀ a q : ℝ, 0 < a → 0 < q → q ≤ 1 →
      (HasPositiveMasterState r q a ↔ a / (r * (a + 1) - 1) < q)) ∧
    (∀ S : ℝ, 0 < S → ∀ L : ℕ, HasPositiveMasterState r ((1 - μ) ^ L) (μ * S)⁻¹ ↔
      (L : ℝ) < log (r + μ * S * (r - 1)) / -log (1 - μ)) ∧
    (∀ S : ℝ, 0 ≤ S → log r / μ ≤ log (r + μ * S * (r - 1)) / μ ∧
      log (r + μ * S * (r - 1)) / μ ≤ log (r + S * (r - 1)) / μ ∧
      (log (r + μ * S * (r - 1)) / μ = log r / μ ↔ S = 0)) ∧
    StrictMonoOn (fun S => log (r + μ * S * (r - 1)) / μ) (Ici 0) ∧
    (∀ S : ℝ, 0 ≤ S → StrictMonoOn (fun r' => log (r' + μ * S * (r' - 1)) / μ) (Ioi 1)) := by
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < 1 - μ := by linarith
  have hq1 : 1 - μ < 1 := by linarith
  refine ⟨fun L => ?_, fun a q ha hq0 hq1 => hasPositiveMasterState_iff hr ha hq0 hq1,
    fun S hS L => ?_, fun S hS => ?_, fun S hS S' hS' hlt => ?_, fun S hS r₁ hr₁ r₂ hr₂ hlt => ?_⟩
  · rw [masterEquilibrium_pos_iff hr]
    exact one_lt_mul_pow_iff hr0 hq0 hq1 L
  · have hs : 0 < μ * S := mul_pos hμ0 hS
    have hσ : 0 < r + μ * S * (r - 1) := by nlinarith
    rw [hasPositiveMasterState_iff hr (inv_pos.2 hs) (pow_pos hq0 L) (pow_le_one₀ hq0.le hq1.le),
      show r * ((μ * S)⁻¹ + 1) - 1 = (r + μ * S * (r - 1)) / (μ * S) by
        field_simp
        ring,
      div_div_eq_mul_div, inv_mul_cancel₀ hs.ne', one_div, inv_lt_iff_one_lt_mul₀' hσ]
    exact one_lt_mul_pow_iff hσ hq0 hq1 L
  · have hk : 0 ≤ S * (r - 1) := mul_nonneg hS (by linarith)
    have h1 : r ≤ r + μ * S * (r - 1) := by nlinarith
    refine ⟨div_le_div_of_nonneg_right (log_le_log hr0 h1) hμ0.le,
      div_le_div_of_nonneg_right (log_le_log (by linarith) (by nlinarith)) hμ0.le, ?_⟩
    rw [div_left_inj₀ hμ0.ne']
    constructor
    · intro h
      have h' := log_injOn_pos (mem_Ioi.2 (by linarith : (0 : ℝ) < r + μ * S * (r - 1)))
        (mem_Ioi.2 hr0) h
      have : μ * (r - 1) * S = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · nlinarith
      · exact h0
    · rintro rfl
      simp
  · have hS0 : (0 : ℝ) ≤ S := hS
    have h1 : r + μ * S * (r - 1) < r + μ * S' * (r - 1) := by
      have := mul_lt_mul_of_pos_left hlt (mul_pos hμ0 (by linarith : (0 : ℝ) < r - 1))
      linarith
    exact div_lt_div_of_pos_right (log_lt_log (by nlinarith) h1) hμ0
  · have hr₁' : 1 < r₁ := hr₁
    have hk : 0 ≤ μ * S := mul_nonneg hμ0.le hS
    have h1 : r₁ + μ * S * (r₁ - 1) < r₂ + μ * S * (r₂ - 1) := by nlinarith
    exact div_lt_div_of_pos_right (log_lt_log (by nlinarith) h1) hμ0

-- For `σ > 0` and `μ > 0`, `σ exp (-μ L) > 1` iff `L < log σ / μ`.
private lemma one_lt_mul_exp_iff {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (L : ℝ) :
    1 < σ * exp (-(μ * L)) ↔ L < log σ / μ := by
  rw [← exp_log hσ, ← exp_add, one_lt_exp_iff, log_exp, lt_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

/-- **Exact error thresholds for an exponential per-copy fidelity.** Let `r > 1` be the relative
replication rate of the master sequence and `μ > 0` the per-site error rate, and let a copy of
`L` informative sites be error-free with probability `q = exp (-μ L)`.
* In Eigen's model the interior master equilibrium `masterEquilibrium r q` is positive iff
  `L < log r / μ`.
* For a stalling factor `S > 0` and the completion rate `a = 1 / (μ S)`, the stalling equations
  have a stationary state with `x > 0` (`HasPositiveMasterState r q a`) iff
  `L < log (r + μ S (r - 1)) / μ`.

The case `S = 0`, no stalling, is Eigen's model of the first item, which has no completion step.

Source's version: S. Rajamani et al. write `q = (1 - μ) ^ L` and give the classical threshold
`L* = (ln r) / μ` (Introduction), approximate `q` by `e^{-μ L}` (Supporting Information, equation
(4), p. S5), take `a = 1 / (μ S)` (p. S10), and give `L_s* = ln[r + μ S (r - 1)] / μ` (Results,
"Modified Error Threshold Including the Effect of Stalling after Mutation"), with the critical
fidelity `q* = a / (r (a + 1) - 1)` derived to leading order in `x` (Supporting Information,
equation (12), p. S7). The exact equivalences for the exponential fidelity are derived here, from
the exact critical fidelity of `HasPositiveMasterState` and from
`Quasispecies.masterEquilibrium_pos_iff`; `errorThreshold_stalling` states the exact conditions
for the fidelity `(1 - μ) ^ L`. With `a = 1 / (μ S)`, the second threshold is exactly the
article's `L_s*`.

Source: S. Rajamani, J. K. Ichida, T. Antal, D. A. Treco, K. Leu, M. A. Nowak, J. W. Szostak and
I. A. Chen, J. Am. Chem. Soc. 132 (2010), 5880–5885, read in PubMed Central (PMC2857888):
Introduction; Results, "Modified Error Threshold Including the Effect of Stalling after
Mutation". The Supporting Information locators, equations (4) and (12), pp. S5–S7, and p. S10,
are those of `errorThreshold_stalling`, not read again here. -/
theorem errorThreshold_stalling_exp {r μ : ℝ} (hr : 1 < r) (hμ : 0 < μ) (L : ℕ) :
    (0 < masterEquilibrium r (exp (-(μ * L))) ↔ (L : ℝ) < log r / μ) ∧
      ∀ S : ℝ, 0 < S → (HasPositiveMasterState r (exp (-(μ * L))) (μ * S)⁻¹ ↔
        (L : ℝ) < log (r + μ * S * (r - 1)) / μ) := by
  have hr0 : 0 < r := by linarith
  have hq1 : exp (-(μ * L)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ.le (Nat.cast_nonneg L)))
  refine ⟨?_, fun S hS => ?_⟩
  · rw [masterEquilibrium_pos_iff hr]
    exact one_lt_mul_exp_iff hr0 hμ L
  · have hs : 0 < μ * S := mul_pos hμ hS
    have hσ : 0 < r + μ * S * (r - 1) := by nlinarith
    rw [hasPositiveMasterState_iff hr (inv_pos.2 hs) (exp_pos _) hq1,
      show r * ((μ * S)⁻¹ + 1) - 1 = (r + μ * S * (r - 1)) / (μ * S) by
        field_simp
        ring,
      div_div_eq_mul_div, inv_mul_cancel₀ hs.ne', one_div, inv_lt_iff_one_lt_mul₀' hσ]
    exact one_lt_mul_exp_iff hσ hμ L

end Domains.Biology.Dynamics.QuasispeciesStalling
