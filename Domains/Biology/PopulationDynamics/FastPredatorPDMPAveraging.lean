/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.BirthDeathBalance
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fast-predator community and its averaged prey chain

Throughout, index `k : ℕ` denotes **`k + 1` living prey**. Thus the reflecting boundary
has index zero; no test function or stationary mass is evaluated at extinction.
-/

@[expose] public section

namespace FastPredator

open Filter
open scoped BigOperators Topology

/-- Demographic parameters: prey birth `b > 0`, background mortality `d ≥ 0`, competition
`c > 0`, predation `B > 0`, conversion efficiency `0 < r < 1`, predator background mortality
`D ≥ 0` and predator competition `C > 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, equations (1)–(2). -/
structure Parameters where
  /-- Per-capita prey birth rate `b > 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
  b : ℝ
  /-- Per-capita background mortality of prey `d ≥ 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
  d : ℝ
  /-- Intraspecific competition coefficient among prey `c > 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
  c : ℝ
  /-- Predation intensity coefficient `B > 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (1)–(2). -/
  B : ℝ
  /-- Efficiency of converting prey biomass into predator biomass, `0 < r < 1`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (1). -/
  r : ℝ
  /-- Per-capita background mortality of predators `D ≥ 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (1). -/
  D : ℝ
  /-- Intraspecific competition coefficient among predators `C > 0`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (1). -/
  C : ℝ
  hb : 0 < b
  hd : 0 ≤ d
  hc : 0 < c
  hB : 0 < B
  hr : 0 < r
  hr_lt : r < 1
  hD : 0 ≤ D
  hC : 0 < C

/-- For demographic parameters `p` and `k+1` prey, the net per-capita predator growth
at zero density is `a = rB(k+1) − D`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (1). -/
noncomputable def Parameters.growth (p : Parameters) (k : ℕ) : ℝ :=
  p.r * p.B * (k + 1 : ℝ) - p.D

/-- For demographic parameters `p` and a fixed count of `k+1` prey, the predator equilibrium
approached from strictly positive initial density is `max ((rB(k+1) − D)/C) 0`.
A trajectory starting at zero stays at zero even when this equilibrium is positive.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (5). -/
noncomputable def Parameters.equilibrium (p : Parameters) (k : ℕ) : ℝ :=
  max (p.growth k / p.C) 0

/-- For demographic parameters `p` and `k+1` prey, the accelerated predator drift at the
nonnegative equilibrium is zero for any real scale `ε` (including Lean's totalized division
at zero; the dynamical model uses `0 < ε ≤ 1`).

Sources: M. Costa, arXiv:1503.02492v5, (5), (18); the identity follows from these formulas. -/
theorem Parameters.equilibrium_drift (p : Parameters) (k : ℕ) (ε : ℝ) :
    p.equilibrium k / ε * (p.growth k - p.C * p.equilibrium k) = 0 := by
  by_cases h : 0 ≤ p.growth k / p.C
  · rw [Parameters.equilibrium, max_eq_left h, mul_comm p.C, div_mul_cancel₀ _ p.hC.ne',
      sub_self, mul_zero]
  · simp [Parameters.equilibrium, max_eq_right (le_of_not_ge h)]

/-- With `k+1` prey and demographic parameters `p`, write `a = rB(k+1) − D`. For scale
`ε > 0`, initial density `h ≥ 0`, and elapsed time `t ≥ 0`, the frozen logistic flow is
`h exp(a t/ε) / (1 + (Ch/a)(exp(a t/ε) − 1))`; at `a = 0` it is `h/(1+Ch t/ε)`.
As a separate convention, scale zero denotes the *averaged* trajectory, identically `h*`;
values for negative inputs extend the formula only.

Sources: M. Costa, arXiv:1503.02492v5, (3)–(5), (18)–(19), Thm. 4.2; the critical branch
solves (18) at zero growth. -/
noncomputable def Parameters.predator (p : Parameters) (ε : ℝ) (k : ℕ) (h t : ℝ) : ℝ :=
  let a := p.growth k
  if ε = 0 then p.equilibrium k else if a = 0 then h / (1 + p.C * h * t / ε)
  else let e := Real.exp (a * t / ε); h * e / (1 + p.C * h / a * (e - 1))

/-- Assume the demographic parameters of §2.1, `rB>D`, at least one prey, initial density
`h ≥ h*₁`, a positive scale `ε` and elapsed time `t ≥ 0`. Then the distance of the frozen
flow from `h*` contracts by at least the factor `exp(−(rB−D)t/ε)`, uniformly in prey count.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.1, (20)–(21); the explicit choice
`δ = rB − D` follows here by convexity of the exponential. -/
theorem Parameters.flow_contraction (p : Parameters) (hp : p.D < p.r * p.B) (k : ℕ)
    {ε h t : ℝ} (hε : 0 < ε) (hh : p.equilibrium 0 ≤ h) (ht : 0 ≤ t) :
    |p.predator ε k h t - p.equilibrium k| ≤
      |h - p.equilibrium k| * Real.exp (-(p.growth 0 * (t / ε))) := by
  let δ := p.growth 0
  let a := p.growth k
  let x := t / ε
  have hδ : 0 < δ := by simpa [δ, Parameters.growth] using sub_pos.mpr hp
  have hδa : δ ≤ a := by
    dsimp [δ, a, Parameters.growth]
    push_cast
    nlinarith only [mul_nonneg (mul_nonneg p.hr.le p.hB.le) (Nat.cast_nonneg (α := ℝ) k)]
  have ha := hδ.trans_le hδa
  have hxh : 0 ≤ x := div_nonneg ht hε.le
  have hδh : δ ≤ p.C * h := by
    have h₁ : δ / p.C ≤ h := (le_max_left _ _).trans hh
    simpa only [mul_comm h p.C] using (div_le_iff₀ p.hC).mp h₁
  let θ := δ / a
  have hθ : 0 ≤ θ := div_nonneg hδ.le ha.le
  have hθ' : θ ≤ 1 := (div_le_one ha).mpr hδa
  let e := Real.exp (a * x)
  let den := 1 + p.C * h / a * (e - 1)
  have he : 1 ≤ e := Real.one_le_exp (mul_nonneg ha.le hxh)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (a * x))
    (sub_nonneg.mpr hθ') hθ (sub_add_cancel 1 θ)
  change Real.exp ((1 - θ) * 0 + θ * (a * x)) ≤ (1 - θ) * Real.exp 0 + θ * e at hconv
  have hθax : θ * (a * x) = δ * x := by dsimp [θ]; field_simp
  rw [mul_zero, zero_add, hθax, Real.exp_zero, mul_one] at hconv
  have hden : Real.exp (δ * x) ≤ den := by
    have hco : θ ≤ p.C * h / a := div_le_div_of_nonneg_right hδh ha.le
    dsimp only [den]
    nlinarith only [hconv, mul_nonneg (sub_nonneg.mpr hco) (sub_nonneg.mpr he)]
  have hd := (Real.exp_pos _).trans_le hden
  have heq : p.equilibrium k = a / p.C := max_eq_left (div_nonneg ha.le p.hC.le)
  have hflow : p.predator ε k h t = h * e / den := by
    have ha' : p.growth k ≠ 0 := ha.ne'
    simp only [Parameters.predator, ite_eq_right hε.ne', ite_eq_right ha']
    rw [show p.growth k * t / ε = a * x by dsimp [a, x]; ring]
  have herr : p.predator ε k h t - p.equilibrium k = (h - p.equilibrium k) / den := by
    rw [hflow, heq, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    dsimp only [den]
    field_simp [ha.ne', p.hC.ne']
    ring
  rw [herr, abs_div, abs_of_pos hd, Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos _) hden

/-- For demographic parameters `p`, the total birth rate with `k+1` living prey is `b(k+1)`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
noncomputable def Parameters.birth (p : Parameters) (k : ℕ) : ℝ := p.b * (k + 1 : ℝ)

/-- For demographic parameters `p`, `k+1` prey and predator density `h ≥ 0`, the mortality
factor is `d + c(k+1) + Bh`, before suppressing deaths at the one-prey boundary. The formula
extends to real `h`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
noncomputable def Parameters.mortality (p : Parameters) (k : ℕ) (h : ℝ) : ℝ :=
  p.d + p.c * (k + 1 : ℝ) + p.B * h

/-- For demographic parameters `p` and density `h ≥ 0`, the death rate with `k+1` prey is
zero for `k = 0` and `(k+1)(d+c(k+1)+Bh)` otherwise; the formula extends to real `h`.

Sources: M. Costa, arXiv:1503.02492v5, §2.1, (2). -/
noncomputable def Parameters.death (p : Parameters) (k : ℕ) (h : ℝ) : ℝ :=
  if k = 0 then 0 else (k + 1 : ℝ) * p.mortality k h

/-- For demographic parameters `p` and any real test sequence `f`, the averaged birth–death
operator adds the upward and downward increments weighted by their rates at `h*`; at index
zero only the birth term remains. On bounded tests this is the generator in (24).

Sources: M. Costa, arXiv:1503.02492v5, Thm. 4.2, (24). -/
noncomputable def Parameters.averagedGenerator (p : Parameters) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  p.birth k * (f (k + 1) - f k) + p.death k (p.equilibrium k) * (f (k - 1) - f k)

/-- For demographic parameters `p`, the unnormalized balance weight of `k+1` prey is the
product of the forward birth rate divided by the reverse equilibrium death rate on each of
the `k` intervening edges. The empty product assigns weight one to a single prey.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.4, (33), in edge-product form. -/
noncomputable def Parameters.weight (p : Parameters) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, p.birth j / p.death (j + 1) (p.equilibrium (j + 1))

/-- For demographic parameters `p` and any index `k`, the mortality factor at the predator
equilibrium for `k+1` prey is strictly positive, even if background mortality is zero.

Sources: M. Costa, arXiv:1503.02492v5, (2), (5); derived from positive competition. -/
theorem Parameters.mortality_equilibrium_pos (p : Parameters) (k : ℕ) :
    0 < p.mortality k (p.equilibrium k) := by
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos p.hd (mul_pos p.hc (by positivity)))
    (mul_nonneg p.hB.le (le_max_right _ _))

/-- For demographic parameters `p` and `k+1` prey, the balance weight is
`b^k / ((k+1) ∏_{i=2}^{k+1} (d+ci+B h*_i))`, including the empty product for `k=0`.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.4, (33). -/
theorem Parameters.weight_formula (p : Parameters) (k : ℕ) :
    p.weight k = p.b ^ k / ((k + 1 : ℝ) *
      ∏ j ∈ Finset.range k, p.mortality (j + 1) (p.equilibrium (j + 1))) := by
  induction k with
  | zero => simp [Parameters.weight]
  | succ k ih =>
    rw [show p.weight (k + 1) = p.weight k *
      (p.birth k / p.death (k + 1) (p.equilibrium (k + 1))) from Finset.prod_range_succ ..,
      ih, Finset.prod_range_succ, pow_succ]
    simp only [Parameters.birth, Parameters.death, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]

/-- For demographic parameters `p`, equilibrium balance weights on all positive prey counts
are summable. Eventually the reverse mortality factor exceeds `2b`, giving geometric decay.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.4; the tail estimate is derived here. -/
theorem Parameters.summable_weight (p : Parameters) : Summable p.weight := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * p.b / p.c)
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk
  have hfloor : 2 * p.b ≤ (k : ℝ) * p.c :=
    ((div_lt_iff₀ p.hc).mp hN).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) p.hc.le)
  let m := p.mortality (k + 1) (p.equilibrium (k + 1))
  have hm : 0 < m := p.mortality_equilibrium_pos _
  have hbound : 2 * p.b ≤ m := by
    dsimp [m, Parameters.mortality]
    push_cast
    nlinarith only [hfloor, p.hc, p.hd,
      mul_nonneg p.hB.le (show 0 ≤ p.equilibrium (k + 1) from le_max_right _ _)]
  have hk' : 0 < (k : ℝ) + 1 + 1 := by positivity
  have hrate : p.birth k / p.death (k + 1) (p.equilibrium (k + 1)) ≤ 1 / 2 := by
    change p.birth k / (if k + 1 = 0 then 0 else _ * m) ≤ _
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ, Parameters.birth]
    apply (div_le_iff₀ (mul_pos hk' hm)).2
    nlinarith only [mul_nonneg hk'.le (sub_nonneg.mpr hbound), p.hb]
  have hr : 0 ≤ p.birth k / p.death (k + 1) (p.equilibrium (k + 1)) := by
    simp only [Parameters.birth, Parameters.death, Nat.succ_ne_zero, ite_false]
    exact div_nonneg (mul_nonneg p.hb.le (by positivity)) (mul_nonneg (by positivity) hm.le)
  rw [show p.weight (k + 1) = p.weight k * _ from Finset.prod_range_succ .., norm_mul,
    Real.norm_of_nonneg hr, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hrate (norm_nonneg _)

/-- For demographic parameters `p`, a real sequence `π` on positive prey counts is nonnegative,
sums to one and satisfies detailed balance on every neighboring edge if and only if its masses
are the equilibrium weights divided by their sum. This characterizes normalized balance, not
by itself stationarity under a transition semigroup.

Sources: M. Costa, arXiv:1503.02492v5, Prop. 4.4, (33). -/
theorem Parameters.normalized_balance_iff (p : Parameters) (π : ℕ → ℝ) :
    ((∀ k, 0 ≤ π k) ∧ HasSum π 1 ∧ ∀ k, p.birth k * π k =
      p.death (k + 1) (p.equilibrium (k + 1)) * π (k + 1)) ↔
      ∀ k, π k = p.weight k / ∑' j, p.weight j := by
  have hb (k : ℕ) : 0 ≤ p.birth k := mul_nonneg p.hb.le (by positivity)
  have hd (k : ℕ) : 0 < p.death (k + 1) (p.equilibrium (k + 1)) := by
    simp only [Parameters.death, Nat.succ_ne_zero, ite_false]
    exact mul_pos (by positivity) (p.mortality_equilibrium_pos _)
  exact ((ProbabilityTheory.birthDeathBalanceWeights_normalized p.birth
    (fun j => p.death j (p.equilibrium j)) hb hd).1 π).trans
    ⟨fun h => h.2, fun h => ⟨p.summable_weight, h⟩⟩

end FastPredator
