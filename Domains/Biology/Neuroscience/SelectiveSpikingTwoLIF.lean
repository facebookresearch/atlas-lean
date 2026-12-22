/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.IntegrateAndFire.Frequency
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selective spiking with a common current

Before the first spike, each cell solves `v' = -a*v + b*u` for the same input `u`.
On the guard-first branch, the time of the full-input/boundary-input strategy is a sum
of two scalar passage times. It need not be minimal among admissible currents.
-/

@[expose] public section

namespace SelectiveSpiking

open Set Filter Real
open MathlibExt.Biology.Biophysics.IntegrateAndFire.Frequency (lifPeriod)
open scoped Topology

/-- Constant-input arc with decay rate `a`, equilibrium `E`, initial voltage `x`, and elapsed
real time `t`: `E - (E - x) exp(-a t)`. For a LIF cell with `a > 0`, sensitivity `b` and
constant input `u`, the equilibrium is `b*u/a`.

Sources: Nandi, Schättler, Ritt & Ching (2017), doi:10.1186/s13408-017-0053-5, Eqs. (11), (28). -/
noncomputable def arc (a E x t : ℝ) : ℝ := E - (E - x) * exp (-(a * t))

/-- A two-piece constant stimulus, specified by a real switching time and its left and right
current levels. Its value at the switch is the right level. Bounds are imposed by `SelectiveHit`.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (17), (41). -/
structure TwoArc where
  switch : ℝ
  left : ℝ
  right : ℝ

/-- For any schedule `p` and real time `t`, the input equals `p.left` for `t < p.switch`
and `p.right` otherwise.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (17), (41). -/
noncomputable def TwoArc.current (p : TwoArc) (t : ℝ) : ℝ :=
  if t < p.switch then p.left else p.right

/-- The pre-reset voltage with initial value `x`, decay `a > 0`, sensitivity `b` and switch
`s ≥ 0`: use the left constant-input arc until `s`, then the right arc from the voltage at `s`
with elapsed time `t-s`. The formula itself is defined for real arguments (division is total).

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (11), (32)–(33). -/
noncomputable def TwoArc.voltage (p : TwoArc) (a b x t : ℝ) : ℝ :=
  let v := arc a (b * p.left / a) x
  if t ≤ p.switch then v t else arc a (b * p.right / a) (v p.switch) (t - p.switch)

/-- For two cells with rates `a₁,a₂`, sensitivities `b₁,b₂`, initial voltages `x,y`, and the
same schedule `p`, a selective first hit at `T` requires `p.switch ≥ 0` and `T ≥ 0`.
The input is measurable and in `[0,U]` throughout `[0,T]`, the second voltage stays at most `G`
throughout `[0,T]`, and the first voltage equals `θ` at `T` and is strictly below `θ` on `[0,T)`.
For `G < θ` the second cell stays below threshold up to and including the pre-impulse value at `T`.
No synaptic kick is modeled here. For post-kick safety, Eq. (10) instead takes
`G < θ - supₜ ρ_syn(t)`, where the supremum bounds the voltage jump in the second cell.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Problem 1, Eqs. (7), (10)–(11). -/
def TwoArc.SelectiveHit (p : TwoArc) (a₁ b₁ a₂ b₂ x y U G θ T : ℝ) : Prop :=
  0 ≤ p.switch ∧ 0 ≤ T ∧ Measurable p.current ∧
    (∀ t ∈ Icc 0 T, p.current t ∈ Icc 0 U ∧ p.voltage a₂ b₂ y t ≤ G) ∧
    p.voltage a₁ b₁ x T = θ ∧ ∀ t ∈ Ico 0 T, p.voltage a₁ b₁ x t < θ

private theorem arc_zero (a E x : ℝ) : arc a E x 0 = x := by simp [arc]

private theorem arc_mono {a E x : ℝ} (ha : 0 < a) (hx : x < E) : StrictMono (arc a E x) := by
  intro s t h
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h ha))) (sub_pos.mpr hx)) E

private theorem arc_deriv {a : ℝ} (ha : 0 < a) (b u x t : ℝ) :
    HasDerivAt (arc a (b * u / a) x) (-a * arc a (b * u / a) x t + b * u) t := by
  let E := b * u / a
  have hd := (((hasDerivAt_id t).const_mul a).neg.exp.const_mul (E - x)).const_sub E
  change HasDerivAt (fun s => E - (E - x) * exp (-(a * s))) _ t
  apply hd.congr_deriv
  change -((E - x) * (exp (-(a * t)) * -(a * 1))) = -a * arc a E x t + b * u
  dsimp [arc, E]
  field_simp [ha.ne']
  ring

private theorem voltage_left (p : TwoArc) (a b x : ℝ) {t : ℝ} (ht : t ≤ p.switch) :
    p.voltage a b x t = arc a (b * p.left / a) x t := by simp [TwoArc.voltage, ht]

private theorem voltage_right (p : TwoArc) (a b x : ℝ) {t : ℝ} (ht : p.switch ≤ t) :
    p.voltage a b x t = arc a (b * p.right / a) (arc a (b * p.left / a) x p.switch)
      (t - p.switch) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [TwoArc.voltage, arc_zero]
  · simp [TwoArc.voltage, not_le.mpr h]

private theorem current_measurable (p : TwoArc) : Measurable p.current :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- For any two-arc schedule switching at `s ≥ 0`, rate `a > 0`, sensitivity `b`, and initial
voltage `x`, the voltage starts at `x`, is continuous through the switch, and solves
`v'(t) = -a*v(t) + b*u(t)` at every `t ≠ s`. Applying this law to each cell with the same `p`
gives the common-input two-cell dynamics; no derivative at the switch is required.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (6), (11). -/
theorem TwoArc.solves (p : TwoArc) {a : ℝ} (ha : 0 < a) (b x : ℝ) (hs : 0 ≤ p.switch) :
    p.voltage a b x 0 = x ∧ Continuous (p.voltage a b x) ∧ ∀ t ≠ p.switch,
      HasDerivAt (p.voltage a b x) (-a * p.voltage a b x t + b * p.current t) t := by
  refine ⟨(voltage_left p a b x hs).trans (arc_zero ..), ?_, ?_⟩
  · unfold TwoArc.voltage
    apply Continuous.if_le (by unfold arc; fun_prop) (by unfold arc; fun_prop)
      continuous_id continuous_const
    intro t ht
    change t = p.switch at ht
    subst t
    simp [arc_zero]
  · intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [voltage_left p a b x h.le, TwoArc.current, ite_eq_left h]
      apply (arc_deriv ha b p.left x t).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with z hz using voltage_left p a b x (le_of_lt hz)
    · rw [voltage_right p a b x h.le, TwoArc.current, ite_eq_right (not_lt.mpr h.le)]
      have hd := (arc_deriv ha b p.right (arc a (b * p.left / a) x p.switch)
        (t - p.switch)).comp t ((hasDerivAt_id t).sub_const p.switch)
      rw [mul_one] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with z hz using voltage_right p a b x (le_of_lt hz)

private theorem arc_hit {a x θ E : ℝ} (ha : 0 < a) (hx : x < θ) (hE : θ < E) :
    let T := lifPeriod (1 / a) x θ E
    0 < T ∧ arc a E x T = θ ∧ ∀ t : ℝ, 0 ≤ t → t < T → arc a E x t < θ := by
  have he (t : ℝ) : -t / (1 / a) = -(a * t) := by simp [div_eq_mul_inv, mul_comm]
  simpa only [arc, lifPeriod, he] using
    (MathlibExt.Biology.Biophysics.IntegrateAndFire.FirstHit.lif_first_hit hx
      (one_div_pos.mpr ha) hE)

/-- **Full-input first hit.** Suppose the two decay rates are positive, `0 ≤ U`, `x < θ < b₁ U/a₁`
for the selected cell, and `y ≤ G` initially. Let `T = (1/a₁) log((b₁ U/a₁-x)/(b₁ U/a₁-θ))`.
If the second cell's full-input voltage at `T` is at most `G`, then full input is admissible
throughout `[0,T]` and the first cell hits `θ` for the first time at `T` (including a simultaneous
guard hit). No assumption on the order of the second cell's initial and equilibrium voltages.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (26), (28), (31). -/
theorem fullInput_firstHit {a₁ b₁ a₂ b₂ x y U G θ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hU : 0 ≤ U) (hx : x < θ) (hE : θ < b₁ * U / a₁)
    (hy : y ≤ G) (hguard : arc a₂ (b₂ * U / a₂) y (lifPeriod (1 / a₁) x θ (b₁ * U / a₁)) ≤ G) :
    let T := lifPeriod (1 / a₁) x θ (b₁ * U / a₁)
    (TwoArc.mk T U U).SelectiveHit a₁ b₁ a₂ b₂ x y U G θ T := by
  let T := lifPeriod (1 / a₁) x θ (b₁ * U / a₁)
  let p : TwoArc := ⟨T, U, U⟩
  change p.SelectiveHit _ _ _ _ _ _ _ _ _ T
  obtain ⟨hT, hend, hpre⟩ := arc_hit ha₁ hx hE
  refine ⟨hT.le, hT.le, current_measurable p, ?_, (voltage_left p a₁ b₁ x le_rfl).trans hend, ?_⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa only [p, TwoArc.current, ite_self] using (show U ∈ Icc 0 U from ⟨hU, le_rfl⟩)
    · rw [voltage_left p a₂ b₂ y ht.2]
      by_cases h : y < b₂ * U / a₂
      · exact ((arc_mono ha₂ h).monotone ht.2).trans hguard
      · have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha₂.le ht.1))
        change b₂ * U / a₂ - (b₂ * U / a₂ - y) * exp (-(a₂ * t)) ≤ G
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr he)]
  · intro t ht
    exact (voltage_left p a₁ b₁ x ht.2.le).trans_lt (hpre t ht.1 ht.2)

/-- **Boundary-arc hitting time (not an optimality claim).** Suppose both rates and sensitivities
are positive, `0 ≤ G`, `y < G < b₂ U/a₂`, and `x < θ`. Write `s` for the first full-input
guard time `(1/a₂) log((b₂ U/a₂-y)/(b₂ U/a₂-G))`, `z` for the first cell's voltage then,
and `c = a₂ G/b₂`. Suppose `z < θ < b₁ c/a₁`. The full-then-boundary schedule is admissible,
keeps cell 2 exactly at `G` after `s`, and first hits `θ` at
`s + (1/a₁) log((b₁ c/a₁-z)/(b₁ c/a₁-θ))`. Its input is `U` below the guard and `c` on it.
For distinct guarded thresholds one takes `G < θ`; the passage formula does not require it.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Eqs. (17), (24), (26), (32)–(33). -/
theorem boundaryArc_firstHit {a₁ b₁ a₂ b₂ x y U G θ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hG : 0 ≤ G) (hy : y < G) (hdrive : G < b₂ * U / a₂) (hx : x < θ)
    (hz : arc a₁ (b₁ * U / a₁) x (lifPeriod (1 / a₂) y G (b₂ * U / a₂)) < θ)
    (hθ : θ < b₁ * (a₂ * G / b₂) / a₁) :
    let s := lifPeriod (1 / a₂) y G (b₂ * U / a₂)
    let z := arc a₁ (b₁ * U / a₁) x s
    let c := a₂ * G / b₂
    let p : TwoArc := ⟨s, U, c⟩
    let T := s + lifPeriod (1 / a₁) z θ (b₁ * c / a₁)
    p.SelectiveHit a₁ b₁ a₂ b₂ x y U G θ T ∧
      (∀ t, s ≤ t → p.voltage a₂ b₂ y t = G) ∧
      ∀ t ∈ Icc 0 T, p.current t = if p.voltage a₂ b₂ y t < G then U else c := by
  let s := lifPeriod (1 / a₂) y G (b₂ * U / a₂)
  let z := arc a₁ (b₁ * U / a₁) x s
  let c := a₂ * G / b₂
  let p : TwoArc := ⟨s, U, c⟩
  let d := lifPeriod (1 / a₁) z θ (b₁ * c / a₁)
  change p.SelectiveHit _ _ _ _ _ _ _ _ _ (s + d) ∧
    (∀ t, s ≤ t → p.voltage a₂ b₂ y t = G) ∧
    ∀ t ∈ Icc 0 (s + d), p.current t = if p.voltage a₂ b₂ y t < G then U else c
  obtain ⟨hs, hgs, hbefore⟩ := arc_hit ha₂ hy hdrive
  obtain ⟨hd, hend, hpre⟩ := arc_hit ha₁ hz hθ
  change 0 < s at hs
  change 0 < d at hd
  have hc : 0 ≤ c := div_nonneg (mul_nonneg ha₂.le hG) hb₂.le
  have hcu : c < U := (div_lt_iff₀ hb₂).mpr (by linarith [(lt_div_iff₀ ha₂).mp hdrive])
  have hfull := (div_lt_div_iff_of_pos_right ha₁).mpr (mul_lt_mul_of_pos_left hcu hb₁)
  have hmono := (arc_mono ha₁ (hx.trans (hθ.trans hfull))).monotone
  have heq : b₂ * c / a₂ = G := by dsimp [c]; field_simp
  have hguard (t : ℝ) (ht : s ≤ t) : p.voltage a₂ b₂ y t = G := by
    rw [voltage_right p a₂ b₂ y ht]
    change arc a₂ (b₂ * c / a₂) (arc a₂ (b₂ * U / a₂) y s) (t - s) = G
    rw [hgs, heq]; simp [arc]
  have hleft (t : ℝ) (ht : t < s) (h0 : 0 ≤ t) : p.voltage a₂ b₂ y t < G :=
    (voltage_left p a₂ b₂ y ht.le).trans_lt (hbefore t h0 ht)
  refine ⟨⟨hs.le, add_nonneg hs.le hd.le, current_measurable p, ?_, ?_, ?_⟩, hguard, ?_⟩
  · intro t ht
    by_cases h : t < s
    · change (if t < s then U else c) ∈ Icc 0 U ∧ _
      exact ⟨(ite_eq_left h).symm ▸ ⟨hc.trans hcu.le, le_rfl⟩, (hleft t h ht.1).le⟩
    · change (if t < s then U else c) ∈ Icc 0 U ∧ _
      exact ⟨(ite_eq_right h).symm ▸ ⟨hc, hcu.le⟩, (hguard t (le_of_not_gt h)).le⟩
  · rw [voltage_right p a₁ b₁ x (show s ≤ s + d by linarith)]
    change arc a₁ (b₁ * c / a₁) z (s + d - s) = θ
    rw [add_sub_cancel_left]
    exact hend
  · intro t ht
    by_cases h : t ≤ s
    · rw [voltage_left p a₁ b₁ x h]
      exact (hmono h).trans_lt hz
    · rw [voltage_right p a₁ b₁ x (le_of_not_ge h)]
      exact hpre _ (by linarith) (by linarith [ht.2])
  · intro t ht
    by_cases h : t < s
    · change (if t < s then U else c) = _
      rw [ite_eq_left h, ite_eq_left (hleft t h ht.1)]
    · change (if t < s then U else c) = _
      rw [ite_eq_right h, hguard t (le_of_not_gt h), ite_eq_right (lt_irrefl _)]

private theorem decay_one_log {q : ℝ} (hq : 0 < q) : exp (-(1 * log q)) = q⁻¹ := by
  rw [one_mul, exp_neg, exp_log hq]

private theorem decay_two_log {q : ℝ} (hq : 0 < q) : exp (-(2 * log q)) = q⁻¹ * q⁻¹ := by
  rw [show -(2 * log q) = -log q + -log q by ring, exp_add, exp_neg, exp_log hq]

private theorem proposed_hit :
    (TwoArc.mk (log (5 / 4)) 1 (1 / 2)).SelectiveHit 2 8 1 2 0 (3 / 4) 1 1 (7 / 4)
      ((1 / 2) * log (7 / 2)) := by
  have hs : lifPeriod (1 / 1) (3 / 4) 1 (2 * 1 / 1) = log (5 / 4) := by norm_num [lifPeriod]
  have hz : arc 2 (8 * 1 / 2) 0 (lifPeriod (1 / 1) (3 / 4) 1 (2 * 1 / 1)) = 36 / 25 := by
    rw [hs]; norm_num [arc, decay_two_log (show (0 : ℝ) < 5 / 4 by norm_num)]
  have h := boundaryArc_firstHit (a₁ := 2) (b₁ := 8) (a₂ := 1) (b₂ := 2) (x := 0)
    (y := 3 / 4) (U := 1) (G := 1) (θ := 7 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hz]; norm_num)
    (by norm_num)
  have htime : log (5 / 4) + (1 / 2) * log (56 / 25) = (1 / 2) * log (7 / 2) := by
    have hl := log_mul (x := ((5 / 4 : ℝ)^2)) (y := (56 / 25 : ℝ)) (by norm_num) (by norm_num)
    rw [log_pow] at hl
    norm_num1 at hl
    linarith
  have hp := h.1
  rw [hz, hs] at hp
  norm_num [lifPeriod] at hp
  rw [htime] at hp
  exact hp

private theorem faster_hit :
    (TwoArc.mk (log (9 / 8)) 0 1).SelectiveHit 2 8 1 2 0 (3 / 4) 1 1 (7 / 4) (log (3 / 2)) := by
  let s := log (9 / 8)
  let T := log (3 / 2)
  let p : TwoArc := ⟨s, 0, 1⟩
  change p.SelectiveHit 2 8 1 2 0 (3 / 4) 1 1 (7 / 4) T
  have hd : T - s = log (4 / 3) := by
    dsimp [T, s]; rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have hsT : s ≤ T := by linarith [show 0 < log (4 / 3 : ℝ) from log_pos (by norm_num)]
  have h₁ (t : ℝ) : arc 2 (8 * p.left / 2) 0 t = 0 := by simp [p, arc]
  have h₂ : arc 1 (2 * p.left / 1) (3 / 4) s = 2 / 3 := by
    change arc 1 (2 * 0 / 1) (3 / 4) (log (9 / 8)) = 2 / 3
    norm_num [arc, decay_one_log (show (0 : ℝ) < 9 / 8 by norm_num), exp_neg, exp_log]
  have end₁ : arc 2 (8 * p.right / 2) 0 (T - s) = 7 / 4 := by
    rw [hd]; norm_num [p, arc, decay_two_log (show (0 : ℝ) < 4 / 3 by norm_num)]
  have end₂ : arc 1 (2 * p.right / 1) (2 / 3) (T - s) = 1 := by
    rw [hd]; norm_num [p, arc, decay_one_log (show (0 : ℝ) < 4 / 3 by norm_num), exp_neg, exp_log]
  have hm₁ := arc_mono (a := (2 : ℝ)) (E := 8 * p.right / 2) (x := 0) (by norm_num)
    (by norm_num [p])
  have hm₂ := arc_mono (a := (1 : ℝ)) (E := 2 * p.right / 1) (x := 2 / 3) (by norm_num)
    (by norm_num [p])
  have hs₀ : 0 ≤ p.switch := (log_pos (by norm_num : (1 : ℝ) < 9 / 8)).le
  refine ⟨hs₀, (log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le, current_measurable p, ?_, ?_, ?_⟩
  · intro t ht
    constructor
    · unfold TwoArc.current; split <;> norm_num [p]
    · by_cases h : t ≤ s
      · rw [voltage_left p 1 2 (3 / 4) h]
        have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
        simp only [p, arc, mul_zero, zero_div, zero_sub, one_mul, neg_mul, neg_neg]
        linarith
      · rw [voltage_right p 1 2 (3 / 4) (le_of_not_ge h), h₂]
        exact (hm₂.monotone (sub_le_sub_right ht.2 s)).trans end₂.le
  · rw [voltage_right p 2 8 0 hsT, h₁]
    exact end₁
  · intro t ht
    by_cases h : t ≤ s
    · rw [voltage_left p 2 8 0 h, h₁]; norm_num
    · rw [voltage_right p 2 8 0 (le_of_not_ge h), h₁, ← end₁]
      exact hm₁ (sub_lt_sub_right ht.2 _)

/-- **A faster admissible current than the boundary feedback.** With `(a₁,b₁)=(2,8)`,
`(a₂,b₂)=(1,2)`, `U=G=1`, threshold `7/4`, and initial voltages `(0,3/4)`, the Case 1 ratio
is `2 > (7/4)/1`. The full-then-half current switches at `log(5/4)` and first spikes at
`(1/2) log(7/2)`. Zero current until `log(9/8)`, followed by full current, first spikes at
`log(3/2)`, strictly earlier. Both obey the current bounds and guard on the entire closed
interval. This compares two feasible schedules, without claiming the faster one is optimal.

Sources: Nandi et al. (2017), doi:10.1186/s13408-017-0053-5, Problem 1 and Proposition 1
(Eqs. (15)–(17)). The parameters and counterexample to optimality are derived here. -/
theorem boundaryArc_not_timeOptimal :
    (7 / 4 : ℝ) / 1 < (8 * 1) / (2 * 2) ∧
    (TwoArc.mk (log (5 / 4)) 1 (1 / 2)).SelectiveHit 2 8 1 2 0 (3 / 4) 1 1 (7 / 4)
      ((1 / 2) * log (7 / 2)) ∧
    (TwoArc.mk (log (9 / 8)) 0 1).SelectiveHit 2 8 1 2 0 (3 / 4) 1 1 (7 / 4) (log (3 / 2)) ∧
    log (3 / 2) < (1 / 2) * log (7 / 2) := by
  refine ⟨by norm_num, proposed_hit, faster_hit, ?_⟩
  have h := log_lt_log (x := ((3 / 2 : ℝ)^2)) (y := (7 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num1 at h
  linarith

end SelectiveSpiking
