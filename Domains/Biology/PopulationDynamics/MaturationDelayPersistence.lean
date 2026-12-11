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
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
noncomputable def update (τ : ℕ) (x y : ℝ) : ℝ :=
  x / (1 + M.α + M.β * x) + M.recruitment τ * y

/-- For natural delay `τ`, entry `i` of the initial history `h` represents time `i−τ`.
After its `τ+1` entries, `N(n+τ+1) = N(n+τ)/(1+α+β N(n+τ)) + m(τ) N(n)`.
The recurrence is defined for any real history; the stability results require nonnegativity.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
noncomputable def population (τ : ℕ) (h : Fin (τ + 1) → ℝ) (n : ℕ) : ℝ :=
  if hn : n < τ + 1 then h ⟨n, hn⟩ else
    M.update τ (M.population τ h (n - 1)) (M.population τ h (n - (τ + 1)))
termination_by n
decreasing_by all_goals omega

private theorem initial (τ : ℕ) (h : Fin (τ + 1) → ℝ) (i : Fin (τ + 1)) :
    M.population τ h i = h i := by rw [population]; simp [i.isLt]

/-- For every natural delay `τ`, history `h` and `n ≥ 0`, the entry at `n+τ+1` is the
Beverton–Holt update applied to the entries at `n+τ` and `n`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19). -/
theorem population_step (τ : ℕ) (h : Fin (τ + 1) → ℝ) (n : ℕ) :
    M.population τ h (n + τ + 1) = M.update τ (M.population τ h (n + τ)) (M.population τ h n) := by
  rw [population, dif_neg (by omega)]
  congr 2 <;> omega

/-- At natural delay `τ` this is the candidate `((1+α)m(τ)−α)/(β(1−m(τ)))`.
It represents a positive equilibrium only under the existence conditions below.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (20). -/
noncomputable def equilibrium (τ : ℕ) : ℝ :=
  ((1 + M.α) * M.recruitment τ - M.α) / (M.β * (1 - M.recruitment τ))

private theorem denom {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + M.α + M.β * x := by
  linarith [M.hα, mul_nonneg M.hβ.le hx]

/-- For a natural delay with `m(τ)<1` and `x ≥ 0`, the constant population `x` is fixed
if and only if `x=0` or `x=((1+α)m(τ)−α)/(β(1−m(τ)))`.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, (19)–(21). -/
theorem fixed_iff {τ : ℕ} (hm : M.recruitment τ < 1) {x : ℝ} (hx : 0 ≤ x) :
    M.update τ x x = x ↔ x = 0 ∨ x = M.equilibrium τ := by
  have hd := (M.denom hx).ne'
  have he := (mul_pos M.hβ (sub_pos.mpr hm)).ne'
  rw [update, ← eq_sub_iff_add_eq, div_eq_iff hd, equilibrium, eq_div_iff he]
  constructor
  · intro h
    have h' : x * (x * (M.β * (1 - M.recruitment τ)) - ((1 + M.α) * M.recruitment τ - M.α)) = 0 := by
      linarith only [h]
    exact (mul_eq_zero.mp h').imp_right sub_eq_zero.mp
  · rintro (rfl | h)
    · ring
    · linear_combination -x * h

private theorem eq_pos_iff {τ : ℕ} (hm : M.recruitment τ < 1) :
    0 < M.equilibrium τ ↔ M.α < (1 + M.α) * M.recruitment τ := by
  rw [equilibrium, div_pos_iff_of_pos_right (mul_pos M.hβ (sub_pos.mpr hm)), sub_pos]

/-- For any natural delay with `m(τ)<1`, a positive fixed population exists exactly when
`α < (1+α)m(τ)`. In that case it is unique and equals the candidate in (20).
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

private noncomputable def P : ℝ := Real.log (1 / M.p)
private theorem P_pos : 0 < M.P := Real.log_pos ((one_lt_div M.hp).mpr M.hp₁)
private noncomputable def curve (t : ℝ) :=
  (M.a - M.b * Real.exp (-M.K * (t + 1))) * Real.exp (-M.P * (t + 1))
private noncomputable def ratio := M.a * M.P / (M.b * (M.P + M.K))
private theorem ratio_pos : 0 < M.ratio := div_pos (mul_pos M.ha M.P_pos)
  (mul_pos M.hb (add_pos M.P_pos M.hK))
private noncomputable def turning := -(Real.log M.ratio) / M.K - 1
private noncomputable def peak := M.ratio ^ (M.P / M.K) * (M.a * M.K / (M.P + M.K))

private theorem curve_nat (τ : ℕ) : M.curve τ = M.recruitment τ := by
  unfold curve recruitment P
  rw [one_div, Real.log_inv, neg_neg, mul_comm (Real.log M.p),
    ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log M.hp]

private theorem at_turning : Real.exp (-M.K * (M.turning + 1)) = M.ratio := by
  rw [turning, show -M.K * (-(Real.log M.ratio) / M.K - 1 + 1) = Real.log M.ratio by
    field_simp [M.hK.ne']; ring, Real.exp_log M.ratio_pos]

private theorem curve_turning : M.curve M.turning = M.peak := by
  rw [curve, M.at_turning, peak, Real.rpow_def_of_pos M.ratio_pos]
  have h : -M.P * (M.turning + 1) = Real.log M.ratio * (M.P / M.K) := by unfold turning; ring
  rw [h, mul_comm (Real.exp _)]
  congr 1
  unfold ratio
  field_simp [M.hb.ne', (add_pos M.P_pos M.hK).ne']; ring

private theorem shape : StrictMonoOn M.curve (Iic M.turning) ∧ StrictAntiOn M.curve (Ici M.turning) := by
  have hd (t : ℝ) : HasDerivAt M.curve (Real.exp (-M.P * (t+1)) *
      (M.b * (M.P + M.K) * Real.exp (-M.K * (t+1)) - M.a * M.P)) t := by
    have h (c : ℝ) := (((hasDerivAt_id t).add_const (1 : ℝ)).const_mul (-c)).exp
    convert (((h M.K).const_mul M.b).const_sub M.a).mul (h M.P) using 1 <;>
      first | rfl | ring
  have hz : M.b * (M.P + M.K) * M.ratio = M.a * M.P := by
    unfold ratio; field_simp [(mul_pos M.hb (add_pos M.P_pos M.hK)).ne']
  have hc : Continuous M.curve := fun x => (hd x).continuousAt
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro t ht
    rw [interior_Iic, mem_Iio] at ht
    rw [(hd t).deriv]
    apply mul_pos (Real.exp_pos _) (sub_pos.mpr _)
    rw [← hz, ← M.at_turning]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [M.hK, mul_pos M.hK (sub_pos.mpr ht)]))
      (mul_pos M.hb (add_pos M.P_pos M.hK))
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr _)
    rw [← hz, ← M.at_turning]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [mul_pos M.hK (sub_pos.mpr ht)]))
      (mul_pos M.hb (add_pos M.P_pos M.hK))

private theorem threshold {τ : ℕ} : M.α < (1+M.α)*M.recruitment τ ↔
    M.α / (1+M.α) < M.curve τ := by
  rw [M.curve_nat, div_lt_iff₀ (by linarith [M.hα] : 0 < 1+M.α), mul_comm]

/-- Write `P=log(1/p)`. If `(aP/(b(P+K)))^(P/K)·aK/(P+K) ≤ α/(1+α)`, then no natural
maturation delay with `m(τ)<1` admits a positive equilibrium, including equality at the peak.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.5. -/
theorem no_positive_of_peak_le (h : let P := Real.log (1/M.p);
    (M.a*P/(M.b*(P+M.K)))^(P/M.K) * (M.a*M.K/(P+M.K)) ≤ M.α/(1+M.α))
    {τ : ℕ} (hm : M.recruitment τ < 1) : ¬ ∃ x, 0 < x ∧ M.update τ x x = x := by
  change M.peak ≤ _ at h
  rw [M.exists_positive_iff hm, M.threshold, not_lt]
  apply le_trans _ h
  rw [← M.curve_turning]
  rcases le_total (τ : ℝ) M.turning with ht | ht
  · exact M.shape.1.monotoneOn ht le_rfl ht
  · exact M.shape.2.antitoneOn le_rfl ht ht

private theorem level_interval {c : ℝ} (hc : 0 < c) (hpeak : c < M.peak) :
    ∃ l r : ℝ, l < M.turning ∧ M.turning < r ∧ ∀ t, c < M.curve t ↔ l < t ∧ t < r := by
  rw [← M.curve_turning] at hpeak
  have cont : Continuous M.curve := by unfold curve; fun_prop
  let L := min M.turning (-(Real.log (M.a/M.b)) / M.K - 1)
  have hL : M.curve L ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply sub_nonpos.mpr
    rw [← div_le_iff₀' M.hb, ← Real.log_le_iff_le_exp (div_pos M.ha M.hb)]
    have h₁ : L ≤ -(Real.log (M.a/M.b)) / M.K - 1 := min_le_right ..
    have h₂ := (le_div_iff₀ M.hK).mp (show L+1 ≤ -(Real.log (M.a/M.b))/M.K by linarith)
    linarith
  let R := max M.turning (-(Real.log (c/M.a)) / M.P - 1)
  have hR : M.curve R ≤ c := by
    have h₁ : -(Real.log (c/M.a)) / M.P - 1 ≤ R := le_max_right ..
    have h₂ := (div_le_iff₀ M.P_pos).mp (show -(Real.log (c/M.a))/M.P ≤ R+1 by linarith)
    have h₃ : Real.exp (-M.P*(R+1)) ≤ c/M.a :=
      (Real.le_log_iff_exp_le (div_pos hc M.ha)).mp (by linarith)
    calc M.curve R ≤ M.a * Real.exp (-M.P*(R+1)) := by
           apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
           linarith [mul_pos M.hb (Real.exp_pos (-M.K*(R+1)))]
         _ ≤ c := (le_div_iff₀' M.ha).mp h₃
  obtain ⟨l, hl, heL⟩ := intermediate_value_Icc (min_le_left M.turning _) cont.continuousOn
    (show c ∈ Icc (M.curve L) (M.curve M.turning) from ⟨hL.trans hc.le, hpeak.le⟩)
  obtain ⟨r, hr, heR⟩ := intermediate_value_Icc' (le_max_left M.turning _) cont.continuousOn
    (show c ∈ Icc (M.curve R) (M.curve M.turning) from ⟨hR, hpeak.le⟩)
  have hl' : l < M.turning := lt_of_le_of_ne hl.2 (fun h => hpeak.ne (h ▸ heL).symm)
  have hr' : M.turning < r := lt_of_le_of_ne hr.1 (fun h => hpeak.ne (h.symm ▸ heR).symm)
  refine ⟨l, r, hl', hr', fun t => ?_⟩
  rcases le_total t M.turning with ht | ht
  · rw [← heL, M.shape.1.lt_iff_lt hl'.le ht, and_iff_left (ht.trans_lt hr')]
  · rw [← heR, M.shape.2.lt_iff_gt hr'.le ht, and_iff_right (hl'.trans_le ht)]

/-- Write `P=log(1/p)`. If the peak `(aP/(b(P+K)))^(P/K)·aK/(P+K)` exceeds `α/(1+α)`,
there exist real `l<r` such that at every natural delay `τ` with `m(τ)<1` a positive equilibrium
exists exactly when `l<τ<r`. There is no assertion that the real interval contains an integer.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.5. -/
theorem persistence_window (h : let P := Real.log (1/M.p);
    M.α/(1+M.α) < (M.a*P/(M.b*(P+M.K)))^(P/M.K) * (M.a*M.K/(P+M.K))) :
    ∃ l r : ℝ, l < r ∧ ∀ τ : ℕ, M.recruitment τ < 1 →
      ((∃ x, 0 < x ∧ M.update τ x x = x) ↔ l < τ ∧ (τ : ℝ) < r) := by
  obtain ⟨l,r,hl,hr,hw⟩ := M.level_interval (div_pos M.hα (by linarith [M.hα])) h
  exact ⟨l, r, hl.trans hr, fun τ hm => (M.exists_positive_iff hm).trans (M.threshold.trans (hw τ))⟩

private theorem turning_eq : M.turning = 1 / M.K * Real.log (M.b*(M.P+M.K)/(M.a*Real.exp M.K*M.P)) := by
  have h₁ := M.ratio_pos.ne'
  have h₂ : M.b*(M.P+M.K)/(M.a*Real.exp M.K*M.P) = M.ratio⁻¹ / Real.exp M.K := by
    unfold ratio; ring_nf
  rw [h₂, Real.log_div (inv_ne_zero h₁) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    turning]
  field_simp [M.hK.ne']; ring

private theorem eq_strict {i j : ℕ} (hi : M.recruitment i < 1) (hj : M.recruitment j < 1)
    (h : M.recruitment i < M.recruitment j) : M.equilibrium i < M.equilibrium j := by
  unfold equilibrium
  rw [div_lt_div_iff₀ (mul_pos M.hβ (sub_pos.mpr hi)) (mul_pos M.hβ (sub_pos.mpr hj))]
  nlinarith only [mul_pos M.hβ (sub_pos.mpr h)]

/-- For natural delays `i<j` with `m(i),m(j)<1`, write `P=log(1/p)` and
`t=(1/K) log(b(P+K)/(a exp(K) P))`. The equilibrium formula increases if `j≤t` and decreases
if `t≤i`; in particular this holds wherever both positive equilibria exist.
Sources: Greyson-Gaito, Streipert and Wolkowicz, arXiv:2507.18765, Theorem 3.6. -/
theorem equilibrium_shape {i j : ℕ} (hij : i < j) (hi : M.recruitment i < 1)
    (hj : M.recruitment j < 1) : let P := Real.log (1/M.p);
    let t := 1/M.K * Real.log (M.b*(P+M.K)/(M.a*Real.exp M.K*P));
    ((j : ℝ) ≤ t → M.equilibrium i < M.equilibrium j) ∧
    (t ≤ (i : ℝ) → M.equilibrium j < M.equilibrium i) := by
  change ((j : ℝ) ≤ _ → _) ∧ (_ ≤ (i : ℝ) → _)
  rw [← M.turning_eq]
  have h : (i : ℝ) < j := by exact_mod_cast hij
  constructor
  · intro hjt
    apply M.eq_strict hi hj
    simpa only [M.curve_nat] using M.shape.1 (h.le.trans hjt) hjt h
  · intro hti
    apply M.eq_strict hj hi
    simpa only [M.curve_nat] using M.shape.2 hti (hti.trans h.le) h

end Model
end MaturationDelay
