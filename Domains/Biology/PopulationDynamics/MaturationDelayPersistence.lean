/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Persistence under a maturation-delay trade-off

Beverton–Holt adult survival and constant juvenile survival give two competing effects of
increasing delay. The window is an open interval of **real** delays, sampled at nonnegative
integers. A strict peak inequality need not put an integer inside the interval.

Sources: C. J. Greyson-Gaito, S. H. Streipert and G. S. K. Wolkowicz, “Adding a fecundity-survival
trade-off to a discrete population model with maturation delay”, Mathematical Biosciences 400
(2026), 109767, https://doi.org/10.1016/j.mbs.2026.109767. Numbering below is that of
https://arxiv.org/abs/2507.18765, §3.1.
-/

@[expose] public section

open Filter Set Topology

namespace MaturationDelay

/-- Positive adult mortality and crowding coefficients `α, β`, fecundity parameters `a, b, K > 0`
with `b exp(-K) < a`, and juvenile survival probability `0 < p < 1`. The additional requirement
`m(τ) < 1` is delay-specific, not imposed at inadmissible real delays.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (7), (10), (12), (15). -/
structure Model where
  α : ℝ
  β : ℝ
  a : ℝ
  b : ℝ
  K : ℝ
  p : ℝ
  hα : 0 < α
  hβ : 0 < β
  ha : 0 < a
  hb : 0 < b
  hK : 0 < K
  hp : 0 < p
  hp₁ : p < 1
  fecund : b * Real.exp (-K) < a

namespace Model

variable (M : Model)

/-- At integer maturation delay `τ ≥ 0` recruitment is `(a − b exp(−K(τ+1))) p^(τ+1)`,
for the parameters of `Model`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (17). -/
noncomputable def recruitment (τ : ℕ) : ℝ :=
  (M.a - M.b * Real.exp (-M.K * (τ + 1 : ℝ))) * M.p ^ (τ + 1)

private theorem recruitment_pos (τ : ℕ) : 0 < M.recruitment τ := by
  have h := Real.exp_le_exp.mpr (show -M.K * (τ + 1 : ℝ) ≤ -M.K by
    nlinarith [mul_nonneg M.hK.le (Nat.cast_nonneg (α := ℝ) τ)])
  exact mul_pos (sub_pos.mpr ((mul_le_mul_of_nonneg_left h M.hb.le).trans_lt M.fecund))
    (pow_pos M.hp _)

/-- For current adult population `x` and delayed population `y`, the update at natural delay `τ`
is `x/(1+α+βx) + m(τ)y`. Used on nonnegative populations.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
noncomputable def update (τ : ℕ) (x y : ℝ) : ℝ :=
  x / (1 + M.α + M.β * x) + M.recruitment τ * y

/-- For natural delay `τ`, entry `i` of the initial history `h` represents time `i−τ`.
After its `τ+1` entries, `N(n+τ+1) = N(n+τ)/(1+α+β N(n+τ)) + m(τ) N(n)`.
The model assumes a nonnegative history. For other real histories the formula still defines a
sequence: if `1+α+β N(n+τ)=0`, Lean sets the adult survival term to zero by `x / 0 = 0`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
noncomputable def population (M : Model) (τ : ℕ) (h : Fin (τ + 1) → ℝ) (n : ℕ) : ℝ :=
  if hn : n < τ + 1 then h ⟨n, hn⟩ else
    M.update τ (population M τ h (n - 1)) (population M τ h (n - (τ + 1)))
termination_by n
decreasing_by all_goals omega

/-- At every initial index `i < τ+1`, the trajectory equals the supplied history entry `h(i)`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`; `τ` is a natural delay.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, initial conditions in (19). -/
theorem population_initial (τ : ℕ) (h : Fin (τ + 1) → ℝ) (i : Fin (τ + 1)) :
    M.population τ h i = h i := by rw [population]; simp [i.isLt]

/-- For every natural delay `τ`, history `h` and `n ≥ 0`, the entry at `n+τ+1` is the
Beverton–Holt update applied to the entries at `n+τ` and `n`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
theorem population_step (τ : ℕ) (h : Fin (τ + 1) → ℝ) (n : ℕ) :
    M.population τ h (n + τ + 1) = M.update τ (M.population τ h (n + τ)) (M.population τ h n) := by
  rw [population, dite_eq_right (by omega)]
  congr 2
  omega

/-- At natural delay `τ` this is the candidate `((1+α)m(τ)−α)/(β(1−m(τ)))`.
It is the positive equilibrium when `α/(1+α) < m(τ) < 1`. At `m(τ)=1`, outside the model's
assumed range, the formula returns zero by Lean's convention `x / 0 = 0`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (20). -/
noncomputable def equilibrium (τ : ℕ) : ℝ :=
  ((1 + M.α) * M.recruitment τ - M.α) / (M.β * (1 - M.recruitment τ))

private theorem denom {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + M.α + M.β * x := by
  linarith [M.hα, mul_nonneg M.hβ.le hx]

/-- For a natural delay with `m(τ)<1` and `x ≥ 0`, the constant population `x` is fixed
if and only if `x=0` or `x=((1+α)m(τ)−α)/(β(1−m(τ)))`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19)–(21). -/
theorem fixed_iff {τ : ℕ} (hm : M.recruitment τ < 1) {x : ℝ} (hx : 0 ≤ x) :
    M.update τ x x = x ↔ x = 0 ∨ x = M.equilibrium τ := by
  have hd := (M.denom hx).ne'
  have he := (mul_pos M.hβ (sub_pos.mpr hm)).ne'
  rw [update, ← eq_sub_iff_add_eq, div_eq_iff hd, equilibrium, eq_div_iff he]
  constructor
  · intro h
    have h' : x * (x * (M.β * (1 - M.recruitment τ)) -
        ((1 + M.α) * M.recruitment τ - M.α)) = 0 := by
      linarith only [h]
    exact (mul_eq_zero.mp h').imp_right sub_eq_zero.mp
  · rintro (rfl | h)
    · ring
    · linear_combination -x * h

private theorem eq_pos_iff {τ : ℕ} (hm : M.recruitment τ < 1) :
    0 < M.equilibrium τ ↔ M.α < (1 + M.α) * M.recruitment τ := by
  rw [equilibrium, div_pos_iff_of_pos_right (mul_pos M.hβ (sub_pos.mpr hm)), sub_pos]

/-- For any natural delay with `m(τ)<1`, a positive fixed population exists exactly when
`α < (1+α)m(τ)`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (20)–(21). -/
theorem exists_positive_iff {τ : ℕ} (hm : M.recruitment τ < 1) :
    (∃ x, 0 < x ∧ M.update τ x x = x) ↔ M.α < (1 + M.α) * M.recruitment τ := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases (M.fixed_iff hm hx.le).mp h with h₀ | he
    · exact (hx.ne' h₀).elim
    · exact (M.eq_pos_iff hm).mp (he ▸ hx)
  · intro h
    have he := (M.eq_pos_iff hm).mpr h
    exact ⟨_, he, (M.fixed_iff hm he.le).mpr (Or.inr rfl)⟩

/-- The loss rate `P = log(1/p)` for juvenile survival probability `0 < p < 1`.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.5. -/
noncomputable def logLoss : ℝ := Real.log (1 / M.p)
private theorem P_pos : 0 < M.logLoss := Real.log_pos ((one_lt_div M.hp).mpr M.hp₁)

/-- At a real delay `t`, the extension of recruitment used to locate the window is
`(a − b exp(−K(t+1))) exp(−P(t+1))`, where `P=log(1/p)`. A real argument need not be a
biologically admissible delay.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (17) and Appendix B. -/
noncomputable def recruitmentAt (t : ℝ) :=
  (M.a - M.b * Real.exp (-M.K * (t + 1))) * Real.exp (-M.logLoss * (t + 1))
private noncomputable def ratio := M.a * M.logLoss / (M.b * (M.logLoss + M.K))
private theorem ratio_pos : 0 < M.ratio := div_pos (mul_pos M.ha M.P_pos)
  (mul_pos M.hb (add_pos M.P_pos M.hK))
private noncomputable def turning := -(Real.log M.ratio) / M.K - 1
private noncomputable def peak := M.ratio ^ (M.logLoss / M.K) * (M.a * M.K / (M.logLoss + M.K))

/-- At every natural delay, the real extension agrees with the discrete recruitment factor.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (17), Appendix B. -/
theorem recruitmentAt_nat (τ : ℕ) : M.recruitmentAt τ = M.recruitment τ := by
  unfold recruitmentAt recruitment logLoss
  rw [one_div, Real.log_inv, neg_neg, mul_comm (Real.log M.p),
    ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log M.hp]

private theorem at_turning : Real.exp (-M.K * (M.turning + 1)) = M.ratio := by
  rw [turning, show -M.K * (-(Real.log M.ratio) / M.K - 1 + 1) = Real.log M.ratio by
    field_simp [M.hK.ne']; ring, Real.exp_log M.ratio_pos]

private theorem curve_turning : M.recruitmentAt M.turning = M.peak := by
  rw [recruitmentAt, M.at_turning, peak, Real.rpow_def_of_pos M.ratio_pos]
  have h : -M.logLoss * (M.turning + 1) = Real.log M.ratio * (M.logLoss / M.K) := by
    unfold turning
    ring
  rw [h, mul_comm (Real.exp _)]
  congr 1
  unfold ratio
  field_simp [M.hb.ne', (add_pos M.P_pos M.hK).ne']
  ring

private theorem shape :
    StrictMonoOn M.recruitmentAt (Iic M.turning) ∧
      StrictAntiOn M.recruitmentAt (Ici M.turning) := by
  have hd (t : ℝ) : HasDerivAt M.recruitmentAt (Real.exp (-M.logLoss * (t + 1)) *
      (M.b * (M.logLoss + M.K) * Real.exp (-M.K * (t + 1)) - M.a * M.logLoss)) t := by
    have h (c : ℝ) := (((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (-c)).exp
    convert (((h M.K).const_mul M.b).const_sub M.a).mul (h M.logLoss) using 1
    · rfl
    · simp only [id_eq]
      ring
  have hz : M.b * (M.logLoss + M.K) * M.ratio = M.a * M.logLoss := by
    rw [ratio, mul_comm, div_mul_cancel₀ _ (mul_pos M.hb (add_pos M.P_pos M.hK)).ne']
  have hc : Continuous M.recruitmentAt :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [interior_Iic, mem_Iio] at ht
    rw [(hd t).deriv]
    apply mul_pos (Real.exp_pos _) (sub_pos.mpr _)
    rw [← hz, ← M.at_turning]
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by nlinarith [mul_pos M.hK (sub_pos.mpr ht)]))
      (mul_pos M.hb (add_pos M.P_pos M.hK))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr _)
    rw [← hz, ← M.at_turning]
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by nlinarith [mul_pos M.hK (sub_pos.mpr ht)]))
      (mul_pos M.hb (add_pos M.P_pos M.hK))

private theorem threshold {τ : ℕ} : M.α < (1 + M.α) * M.recruitment τ ↔
    M.α / (1 + M.α) < M.recruitmentAt τ := by
  rw [M.recruitmentAt_nat, div_lt_iff₀ (by linarith [M.hα] : 0 < 1 + M.α), mul_comm]

/-- Write `P=log(1/p)`. If `(aP/(b(P+K)))^(P/K)·aK/(P+K) ≤ α/(1+α)`, then no natural
maturation delay with `m(τ)<1` admits a positive equilibrium, including equality at the peak.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.5. -/
theorem no_positive_of_peak_le (h : let P := Real.log (1 / M.p);
    (M.a * P / (M.b * (P + M.K))) ^ (P / M.K) * (M.a * M.K / (P + M.K)) ≤ M.α / (1 + M.α))
    {τ : ℕ} (hm : M.recruitment τ < 1) : ¬ ∃ x, 0 < x ∧ M.update τ x x = x := by
  change M.peak ≤ _ at h
  rw [M.exists_positive_iff hm, M.threshold, not_lt]
  apply le_trans _ h
  rw [← M.curve_turning]
  rcases le_total (τ : ℝ) M.turning with ht | ht
  · exact M.shape.1.monotoneOn ht le_rfl ht
  · exact M.shape.2.antitoneOn le_rfl ht ht

private theorem level_interval {c : ℝ} (hc : 0 < c) (hpeak : c < M.peak) :
    ∃ l r : ℝ, l < M.turning ∧ M.turning < r ∧ M.recruitmentAt l = c ∧ M.recruitmentAt r = c ∧
      ∀ t, c < M.recruitmentAt t ↔ l < t ∧ t < r := by
  rw [← M.curve_turning] at hpeak
  have cont : Continuous M.recruitmentAt := by unfold recruitmentAt; fun_prop
  let L := min M.turning (-(Real.log (M.a / M.b)) / M.K - 1)
  have hL : M.recruitmentAt L ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    rw [← div_le_iff₀' M.hb, ← Real.log_le_iff_le_exp (div_pos M.ha M.hb)]
    have h₁ : L ≤ -(Real.log (M.a / M.b)) / M.K - 1 := min_le_right ..
    have h₂ := (le_div_iff₀ M.hK).mp (show L + 1 ≤ -(Real.log (M.a / M.b)) / M.K by linarith)
    linarith
  let R := max M.turning (-(Real.log (c / M.a)) / M.logLoss - 1)
  have hR : M.recruitmentAt R ≤ c := by
    have h₁ : -(Real.log (c / M.a)) / M.logLoss - 1 ≤ R := le_max_right ..
    have h₂ := (div_le_iff₀ M.P_pos).mp (show -(Real.log (c / M.a)) / M.logLoss ≤ R + 1 by linarith)
    have h₃ : Real.exp (-M.logLoss * (R + 1)) ≤ c / M.a :=
      (Real.le_log_iff_exp_le (div_pos hc M.ha)).mp (by linarith)
    calc M.recruitmentAt R ≤ M.a * Real.exp (-M.logLoss * (R + 1)) := by
           apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
           linarith [mul_pos M.hb (Real.exp_pos (-M.K * (R + 1)))]
         _ ≤ c := (le_div_iff₀' M.ha).mp h₃
  obtain ⟨l, hl, heL⟩ := intermediate_value_Icc (min_le_left M.turning _) cont.continuousOn
    (show c ∈ Icc (M.recruitmentAt L) (M.recruitmentAt M.turning) from ⟨hL.trans hc.le, hpeak.le⟩)
  obtain ⟨r, hr, heR⟩ := intermediate_value_Icc' (le_max_left M.turning _) cont.continuousOn
    (show c ∈ Icc (M.recruitmentAt R) (M.recruitmentAt M.turning) from ⟨hR, hpeak.le⟩)
  have hl' : l < M.turning := lt_of_le_of_ne hl.2 (fun h => hpeak.ne (h ▸ heL).symm)
  have hr' : M.turning < r := lt_of_le_of_ne hr.1 (fun h => hpeak.ne (h.symm ▸ heR).symm)
  refine ⟨l, r, hl', hr', heL, heR, fun t => ?_⟩
  rcases le_total t M.turning with ht | ht
  · rw [← heL, M.shape.1.lt_iff_lt hl'.le ht, and_iff_left (ht.trans_lt hr')]
  · rw [← heR, M.shape.2.lt_iff_gt hr'.le ht, and_iff_right (hl'.trans_le ht)]

/-- Write `P=log(1/p)`. If the peak `(aP/(b(P+K)))^(P/K)·aK/(P+K)` exceeds `α/(1+α)`,
there exist real `l<r` with recruitment equal to the threshold at both endpoints and strictly
above it exactly on `(l,r)`. At every natural delay `τ` with `m(τ)<1` a positive equilibrium
exists exactly when `l<τ<r`. There is no assertion that the real interval contains an integer.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.5. -/
theorem persistence_window (h : let P := Real.log (1 / M.p);
    M.α / (1 + M.α) < (M.a * P / (M.b * (P + M.K))) ^ (P / M.K) * (M.a * M.K / (P + M.K))) :
    ∃ l r : ℝ, l < r ∧ M.recruitmentAt l = M.α / (1 + M.α) ∧
      M.recruitmentAt r = M.α / (1 + M.α) ∧
      (∀ t, M.α / (1 + M.α) < M.recruitmentAt t ↔ l < t ∧ t < r) ∧
      ∀ τ : ℕ, M.recruitment τ < 1 → ((∃ x, 0 < x ∧ M.update τ x x = x) ↔ l < τ ∧ (τ : ℝ) < r) := by
  obtain ⟨l, r, hl, hr, h₁, h₂, hw⟩ := M.level_interval (div_pos M.hα (by linarith [M.hα])) h
  exact ⟨l, r, hl.trans hr, h₁, h₂, hw, fun τ hm =>
    (M.exists_positive_iff hm).trans (M.threshold.trans (hw τ))⟩

private theorem turning_eq : M.turning =
    1 / M.K * Real.log (M.b * (M.logLoss + M.K) / (M.a * Real.exp M.K * M.logLoss)) := by
  have h₁ := M.ratio_pos.ne'
  have h₂ : M.b * (M.logLoss + M.K) / (M.a * Real.exp M.K * M.logLoss) =
      M.ratio⁻¹ / Real.exp M.K := by
    unfold ratio
    rw [inv_div]
    ring
  rw [h₂, Real.log_div (inv_ne_zero h₁) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    turning]
  field_simp [M.hK.ne']

private theorem eq_strict {i j : ℕ} (hi : M.recruitment i < 1) (hj : M.recruitment j < 1)
    (h : M.recruitment i < M.recruitment j) : M.equilibrium i < M.equilibrium j := by
  unfold equilibrium
  rw [div_lt_div_iff₀ (mul_pos M.hβ (sub_pos.mpr hi)) (mul_pos M.hβ (sub_pos.mpr hj))]
  nlinarith only [mul_pos M.hβ (sub_pos.mpr h)]

/-- For natural delays `i<j` with `m(i),m(j)<1`, write `P=log(1/p)` and
`t=(1/K) log(b(P+K)/(a exp(K) P))`. The equilibrium formula increases if `j≤t` and decreases
if `t≤i`; in particular this holds wherever both positive equilibria exist.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.6. -/
theorem equilibrium_shape {i j : ℕ} (hij : i < j) (hi : M.recruitment i < 1)
    (hj : M.recruitment j < 1) : let P := Real.log (1 / M.p);
    let t := 1 / M.K * Real.log (M.b * (P + M.K) / (M.a * Real.exp M.K * P));
    ((j : ℝ) ≤ t → M.equilibrium i < M.equilibrium j) ∧
    (t ≤ (i : ℝ) → M.equilibrium j < M.equilibrium i) := by
  have hturn := M.turning_eq
  unfold logLoss at hturn
  dsimp only
  rw [← hturn]
  have h : (i : ℝ) < j := by exact_mod_cast hij
  constructor
  · intro hjt
    apply M.eq_strict hi hj
    simpa only [M.recruitmentAt_nat] using M.shape.1 (h.le.trans hjt) hjt h
  · intro hti
    apply M.eq_strict hj hi
    simpa only [M.recruitmentAt_nat] using M.shape.2 hti (hti.trans h.le) h

-- A property of a full block propagates if each update preserves it at its two inputs.
private theorem propagate (τ s : ℕ) {A : ℕ → Prop}
    (base : ∀ n, s ≤ n → n ≤ s + τ → A n)
    (advance : ∀ n, s ≤ n → A (n + τ) → A n → A (n + τ + 1)) : ∀ n, s ≤ n → A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h₀ : n ≤ s + τ
    · exact base n hn h₀
    · let k := n - (τ + 1)
      have hk : k + τ + 1 = n := by dsimp [k]; omega
      exact hk ▸ advance k (by omega) (ih (k + τ) (by omega) (by omega))
        (ih k (by omega) (by omega))

private theorem nonneg {τ : ℕ} {h : Fin (τ + 1) → ℝ} (hh : ∀ i, 0 ≤ h i) (n : ℕ) :
    0 ≤ M.population τ h n := by
  apply propagate τ 0 (A := fun n => 0 ≤ M.population τ h n) _ _ n (Nat.zero_le n)
  · intro j _ hj
    let i : Fin (τ + 1) := ⟨j, by omega⟩
    exact (M.population_initial τ h i).symm ▸ hh i
  · intro j _ hx hy
    rw [M.population_step, update]
    exact add_nonneg (div_nonneg hx (M.denom hx).le) (mul_nonneg (M.recruitment_pos τ).le hy)

private noncomputable def slope (x e : ℝ) :=
  (1 + M.α) / ((1 + M.α + M.β * x) * (1 + M.α + M.β * e))

private theorem slope_nonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) : 0 ≤ M.slope x e :=
  div_nonneg (by linarith [M.hα]) (mul_pos (M.denom hx) (M.denom he)).le

private theorem slope_anti {l x e : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) (he : 0 ≤ e) :
    M.slope x e ≤ M.slope l e := by
  apply div_le_div_of_nonneg_left (by linarith [M.hα]) (mul_pos (M.denom hl) (M.denom he))
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg M.hβ.le (sub_nonneg.mpr hx)])
    (M.denom he).le

private theorem gap {τ : ℕ} {e x : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) (y : ℝ)
    (hf : M.update τ e e = e) :
    M.update τ x y - e = M.slope x e * (x - e) + M.recruitment τ * (y - e) := by
  have h : M.update τ x y - M.update τ e e =
      M.slope x e * (x - e) + M.recruitment τ * (y - e) := by
    have hfrac : x / (1 + M.α + M.β * x) - e / (1 + M.α + M.β * e) = M.slope x e * (x - e) := by
      rw [div_sub_div _ _ (M.denom hx).ne' (M.denom he).ne', slope, div_mul_eq_mul_div]
      congr 1
      ring
    unfold update
    linarith only [hfrac]
  rwa [hf] at h

private theorem abs_gap {τ : ℕ} {e l x : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (hx : l ≤ x) (y : ℝ)
    (hf : M.update τ e e = e) : |M.update τ x y - e| ≤
    (M.slope l e + M.recruitment τ) * max |x - e| |y - e| := by
  rw [M.gap he (hl.trans hx) y hf, add_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (M.slope_nonneg (hl.trans hx) he),
    abs_of_pos (M.recruitment_pos τ)]
  exact add_le_add (mul_le_mul (M.slope_anti hl hx he) (le_max_left ..) (abs_nonneg _)
    (M.slope_nonneg hl he)) (mul_le_mul_of_nonneg_left (le_max_right ..) (M.recruitment_pos τ).le)

private theorem ball_bound {τ s : ℕ} {u : ℕ → ℝ} {e q B : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (bound : ∀ n, s ≤ n → n ≤ s + τ → |u n - e| ≤ B)
    (step : ∀ n, s ≤ n → |u (n + τ + 1) - e| ≤ q * max |u (n + τ) - e| |u n - e|) :
    ∀ n, s ≤ n → |u n - e| ≤ B := by
  apply propagate τ s bound
  intro n hn hx hy
  exact (step n hn).trans ((mul_le_mul_of_nonneg_left (max_le hx hy) hq).trans
    (mul_le_of_le_one_left ((abs_nonneg _).trans hy) hq₁))

private theorem contraction {τ s : ℕ} {u : ℕ → ℝ} {e q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (step : ∀ n, s ≤ n → |u (n + τ + 1) - e| ≤ q * max |u (n + τ) - e| |u n - e|) :
    Tendsto u atTop (𝓝 e) := by
  obtain ⟨i, _, hi⟩ := (Finset.range (τ + 1)).exists_max_image (fun j => |u (s + j) - e|)
    (Finset.nonempty_range_add_one)
  let B := |u (s + i) - e|
  have bounds (k : ℕ) : ∀ n, s + k * (τ + 1) ≤ n → |u n - e| ≤ q ^ k * B := by
    induction k with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul]
      apply ball_bound hq hq₁.le _ step
      intro n hn hn'
      have h := hi (n - s) (Finset.mem_range.mpr (by omega))
      simpa only [Nat.add_sub_of_le hn] using h
    | succ k ih =>
      intro n hn
      rw [Nat.succ_mul] at hn
      let j := n - (τ + 1)
      have hj : j + τ + 1 = n := by dsimp [j]; omega
      have h := step j (by omega)
      rw [hj] at h
      calc |u n - e| ≤ q * max |u (j + τ) - e| |u j - e| := h
           _ ≤ q * (q ^ k * B) := mul_le_mul_of_nonneg_left (max_le (ih _ (by omega))
             (ih _ (by omega))) hq
           _ = q ^ (k + 1) * B := by ring
  have hlim : Tendsto (fun k : ℕ => q ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).mul_const B
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨s + k * (τ + 1), fun n hn => (bounds k n hn).trans_lt hk⟩

/-- An equilibrium value `e` at natural delay `τ` is Lyapunov stable relative to nonnegative
histories if for every `ε>0` some `δ>0` ensures that histories within `δ` of `e` at each entry
stay within `ε` at every later time (also including the initial block).
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorems 3.8–3.10. -/
def Stable (τ : ℕ) (e : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ h i) → (∀ i, |h i - e| < δ) →
    ∀ n, |M.population τ h n - e| < ε

private theorem stable_of_slope {τ : ℕ} {e : ℝ} (he : 0 ≤ e) (hf : M.update τ e e = e)
    (h₁ : M.slope 0 e + M.recruitment τ ≤ 1) : M.Stable τ e := by
  intro ε hε
  refine ⟨ε / 2, by linarith, ?_⟩
  intro h hh hclose n
  apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
  apply ball_bound (s := 0) (τ := τ) (add_nonneg (M.slope_nonneg le_rfl he)
    (M.recruitment_pos τ).le) h₁ _ _ n (Nat.zero_le n)
  · intro j _ hj
    let i : Fin (τ + 1) := ⟨j, by omega⟩
    exact (M.population_initial τ h i).symm ▸ (hclose i).le
  · intro j _
    rw [M.population_step]
    exact M.abs_gap he le_rfl (M.nonneg hh _) _ hf

/-- If `(1+α)m(τ)<α` at a natural delay, zero is the only nonnegative fixed population. It is
Lyapunov stable and every trajectory from a nonnegative history tends to zero.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.8. -/
theorem extinction {τ : ℕ} (hsub : (1 + M.α) * M.recruitment τ < M.α) :
    (∀ x : ℝ, 0 ≤ x → (M.update τ x x = x ↔ x = 0)) ∧ M.Stable τ 0 ∧
    ∀ h : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ h i) → Tendsto (M.population τ h) atTop (𝓝 0) := by
  have hc : 0 < 1 + M.α := by linarith [M.hα]
  have hq : M.slope 0 0 + M.recruitment τ < 1 := by
    simp only [slope, mul_zero, add_zero, div_mul_eq_div_div, div_self hc.ne']
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ hc]
    linarith only [hsub]
  have hm : M.recruitment τ < 1 := by linarith [M.slope_nonneg (x := 0) (e := 0) le_rfl le_rfl]
  have hf : M.update τ 0 0 = 0 := by simp [update]
  refine ⟨?_, M.stable_of_slope le_rfl hf hq.le, ?_⟩
  · intro x hx
    constructor
    · intro h
      by_contra h₀
      have : 0 < x := lt_of_le_of_ne hx (Ne.symm h₀)
      exact hsub.not_gt ((M.exists_positive_iff hm).mp ⟨x, this, h⟩)
    · rintro rfl
      exact hf
  · intro h hh
    apply contraction (τ := τ) (s := 0) (add_nonneg (M.slope_nonneg le_rfl le_rfl)
      (M.recruitment_pos τ).le) hq
    intro j _
    rw [M.population_step]
    exact M.abs_gap le_rfl le_rfl (M.nonneg hh _) _ hf

private theorem positive_tail {τ : ℕ} {h : Fin (τ + 1) → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hnz : ∃ i, 0 < h i) : ∃ s, ∀ n ≥ s, 0 < M.population τ h n := by
  obtain ⟨i, hi⟩ := hnz
  have hstart : 0 < M.population τ h (i + τ + 1) := by
    rw [M.population_step, update, M.population_initial]
    exact add_pos_of_nonneg_of_pos (div_nonneg (M.nonneg hh _) (M.denom (M.nonneg hh _)).le)
      (mul_pos (M.recruitment_pos τ) hi)
  refine ⟨i + τ + 1, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hstart
  | succ n hn ih =>
    have hstep := M.population_step τ h (n - τ)
    rw [Nat.sub_add_cancel (by omega : τ ≤ n)] at hstep
    rw [hstep, update]
    exact add_pos_of_pos_of_nonneg (div_pos ih (M.denom ih.le))
      (mul_nonneg (M.recruitment_pos τ).le (M.nonneg hh _))

private theorem attractive {τ : ℕ} {e : ℝ} (he : 0 < e) (hf : M.update τ e e = e)
    (hs : M.slope 0 e + M.recruitment τ = 1) {h : Fin (τ + 1) → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hnz : ∃ i, 0 < h i) : Tendsto (M.population τ h) atTop (𝓝 e) := by
  obtain ⟨s, hpos⟩ := M.positive_tail hh hnz
  obtain ⟨i, _, hi⟩ := (Finset.range (τ + 1)).exists_min_image (fun j => M.population τ h (s + j))
    (Finset.nonempty_range_add_one)
  let l := min e (M.population τ h (s + i))
  have hl : 0 < l := lt_min he (hpos _ (by omega))
  have hle : l ≤ e := min_le_left ..
  have lower (n : ℕ) (hn : s ≤ n) : l ≤ M.population τ h n := by
    apply propagate τ s (A := fun j => l ≤ M.population τ h j) _ _ n hn
    · intro j hj hj'
      have bound := hi (j - s) (Finset.mem_range.mpr (by omega))
      rw [Nat.add_sub_of_le hj] at bound
      exact (min_le_right ..).trans bound
    · intro j _ hx hy
      rw [M.population_step]
      have eqn := M.gap he.le (hl.le.trans hx) (M.population τ h j) hf
      have hanti := M.slope_anti (l := 0) le_rfl (hl.le.trans hx) he.le
      have h₁ := mul_le_mul_of_nonpos_right hanti (sub_nonpos.mpr hle)
      have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hx e)
        (M.slope_nonneg (hl.le.trans hx) he.le)
      have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_right hy e) (M.recruitment_pos τ).le
      nlinarith only [eqn, h₁, h₂, h₃, congrArg (fun z : ℝ => z * (l - e)) hs]
  have hlt : M.slope l e < M.slope 0 e := by
    apply div_lt_div_of_pos_left (by linarith [M.hα])
      (mul_pos (M.denom (x := 0) le_rfl) (M.denom he.le))
    apply mul_lt_mul_of_pos_right _ (M.denom he.le)
    linarith [mul_pos M.hβ hl]
  apply contraction (τ := τ) (s := s) (add_nonneg (M.slope_nonneg hl.le he.le)
    (M.recruitment_pos τ).le) (by linarith : M.slope l e + M.recruitment τ < 1)
  intro j hj
  rw [M.population_step]
  exact M.abs_gap he.le hl.le (lower _ (by omega)) _ hf

/-- If `m(τ)<1` and `(1+α)m(τ)>α` at a natural delay, the equilibrium (20) is positive, is the
unique positive fixed population and is Lyapunov stable. Every nonnegative initial history not
identically zero converges to it, whereas the extinction equilibrium is unstable.
Parameters: `α, β, a, b, K > 0`, `a > b exp(−K)` and `0 < p < 1`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorems 3.9 and 3.10. -/
theorem persistence {τ : ℕ} (hm : M.recruitment τ < 1) (hsup : M.α < (1 + M.α) * M.recruitment τ) :
    let e := M.equilibrium τ
    0 < e ∧ (∀ x : ℝ, 0 < x → (M.update τ x x = x ↔ x = e)) ∧ M.Stable τ e ∧
    (∀ h : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ h i) → (∃ i, 0 < h i) →
      Tendsto (M.population τ h) atTop (𝓝 e)) ∧ ¬ M.Stable τ 0 := by
  let e := M.equilibrium τ
  have he : 0 < e := (M.eq_pos_iff hm).mpr hsup
  have hf : M.update τ e e = e := (M.fixed_iff hm he.le).mpr (Or.inr rfl)
  have hs : M.slope 0 e + M.recruitment τ = 1 := by
    have h := hf
    rw [update, ← eq_sub_iff_add_eq, div_eq_iff (M.denom he.le).ne'] at h
    have hh : e * ((1 - M.recruitment τ) * (1 + M.α + M.β * e) - 1) = 0 := by linarith only [h]
    have hd := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he.ne')
    have hc : 1 + M.α ≠ 0 := by linarith [M.hα]
    simp only [slope, mul_zero, add_zero, div_mul_eq_div_div, div_self hc]
    rw [← eq_sub_iff_add_eq, div_eq_iff (M.denom he.le).ne']
    exact hd.symm
  refine ⟨he, fun x hx => (M.fixed_iff hm hx.le).trans (or_iff_right hx.ne'),
    M.stable_of_slope he.le hf hs.le, fun _ => M.attractive he hf hs, ?_⟩
  intro hz
  obtain ⟨δ, hδ, hstay⟩ := hz (e / 2) (by linarith)
  let h : Fin (τ + 1) → ℝ := fun _ => δ / 2
  have hpos (i : Fin (τ + 1)) : 0 < h i := by dsimp [h]; linarith
  have hc := M.attractive he hf hs (fun i => (hpos i).le) ⟨0, hpos 0⟩
  obtain ⟨n, hn⟩ := (hc.eventually_const_lt (show e / 2 < e by linarith)).exists
  have hsmall (i : Fin (τ + 1)) : |h i - 0| < δ := by
    rw [sub_zero, abs_of_pos (hpos i)]
    dsimp [h]
    linarith
  have hbound := hstay h (fun i => (hpos i).le) hsmall n
  rw [sub_zero, abs_of_nonneg (M.nonneg (fun i => (hpos i).le) n)] at hbound
  exact hn.not_gt hbound

end Model
end MaturationDelay
