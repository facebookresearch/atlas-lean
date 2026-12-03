/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Reliability.IntegratedHazardClock
import MathlibExt.Probability.Reliability.HazardRate
import MathlibExt.Analysis.SpecialFunctions.Integrals.AffineReciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First events of the time-inhomogeneous structured coalescent

Time is age, increasing from the present into the past. The size `ν` is scaled by generation
length and has units of time: a pair in `i` coalesces at rate `1 / ν i t`. In a diploid
Wright–Fisher convention with `N` individuals and generation duration `g`, `ν = 2 N g`;
in gene-copy units the size multiplier is already included. The forward parameter `m i j` is a
fraction **of the source** `i` per unit time, not a fraction of arrivals in `j`. The flow divided
by the recipient's size is the rate of a backward change of lineage label, in inverse time units.
Counts are fixed until the first event or the end of the current species interval. Ages in the
model are nonnegative; the algebra and elapsed-time clock lemmas also allow other real origins.

## Reference

J. Heled, D. Bryant and A. J. Drummond, *Simulating gene trees under the multispecies coalescent
and time-dependent migration*, BMC Evolutionary Biology 13 (2013), 44, Eqs. (1)–(5) and
“Migration under a species tree”. <https://doi.org/10.1186/1471-2148-13-44>
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open ProbabilityTheory.IntegratedHazardClock

namespace Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards

/-- A backward event channel is a coalescence in one population or an ordered move between
**distinct** populations. Empty and singleton populations may have inactive channels. -/
abbrev Channel (ι : Type*) := Sum ι {p : ι × ι // p.1 ≠ p.2}

/-- A lineage in `i` changes its label backwards to `j` at per-time rate
`m j i t * ν j t / ν i t`: the forward source is `j`, the receiving label is `i`, and `m j i`
is the emigration fraction per unit time out of `j`. The ratio converts it to the incoming
fraction in `i`. The formula returns zero when `ν i t = 0` by real division in Lean;
that value has no positive-size model interpretation. -/
def backwardRate {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (i j : ι) (t : ℝ) : ℝ :=
  m j i t * ν j t / ν i t

/-- For fixed counts `l` at age `t`, the coalescence channel in `i` has rate
`(l i).choose 2 / ν i t`. The directed backward channel `i → j`, `i ≠ j`, has rate
`l i * (m j i t * ν j t / ν i t)`. Thus fewer than two lineages give zero coalescence rate,
and zero lineages give zero outgoing rate. A zero denominator also returns zero by convention. -/
def eventRate {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) :
    Channel ι → ℝ → ℝ
  | .inl i, t => (l i).choose 2 / ν i t
  | .inr ⟨(i, j), _⟩, t => l i * backwardRate ν m i j t

/-- The count-weighted rates are measurable for measurable histories. -/
theorem measurable_eventRate {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    (hν : ∀ i, Measurable (ν i)) (hm : ∀ i j, Measurable (m i j)) (l : ι → ℕ)
    (e : Channel ι) : Measurable (eventRate ν m l e) := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · exact measurable_const.div (hν i)
  · exact measurable_const.mul (((hm j i).mul (hν j)).div (hν i))

/-- Nonnegative emigration fractions and positive sizes give nonnegative channel intensities. -/
theorem eventRate_nonneg {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ} {t : ℝ}
    (hν : ∀ i, 0 < ν i t) (hm : ∀ i j, 0 ≤ m i j t) (l : ι → ℕ) (e : Channel ι) :
    0 ≤ eventRate ν m l e t := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · exact div_nonneg (Nat.cast_nonneg _) (hν i).le
  · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg (hm j i) (hν j).le) (hν i).le)

/-- With `d` current populations there are `d` coalescence and `d(d-1)` directed move
channels before discarding inactive clocks. -/
theorem card_channel (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Channel ι) = Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) := by
  let e : {p : ι × ι // p.1 ≠ p.2} ≃ (i : ι) × {j : ι // j ≠ i} :=
    { toFun := fun p => ⟨p.1.1, p.1.2, Ne.symm p.2⟩
      invFun := fun p => ⟨(p.1, p.2.1), Ne.symm p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp [Channel, Fintype.card_congr e, Fintype.card_sigma]

/-- For finitely many populations and fixed lineage counts `l`, let `hₑ` be each
channel rate, interval-integrable between `τ` and `T`. The auxiliary `epochLaw` is the product
of independent Poisson random measures with intensity `max (hₑ,0) dx` on `(τ,T]` (empty for
`T ≤ τ`). It describes the race up to the first event, not subsequent changes of the counts. -/
def epochLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → ℝ → ℝ)
    (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) (τ T : ℝ)
    (hi : ∀ e, IntervalIntegrable (eventRate ν m l e) volume τ T) :
    Measure (Channel ι → Measure ℝ) := by
  let _ e := isFiniteMeasure_epochIntensity (hi e)
  exact Measure.pi fun e => MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
    (epochIntensity (eventRate ν m l e) τ T)

/-- Suppose the fractions from `a` into daughters `j,k` are the fraction into their parent `b`
multiplied by `ν j / ν b` and `ν k / ν b`, at age `t`, with positive daughter sizes summing to
`ν b`. Then the daughter fractions sum to the parent fraction, and both backward rates toward
`a` equal `backwardRate ν m b a t`. This concerns the proportional-split convention only. -/
theorem backwardRate_proportional_split {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (a b j k : ι) (t : ℝ) (hj : 0 < ν j t) (hk : 0 < ν k t)
    (hs : ν b t = ν j t + ν k t)
    (hmj : m a j t = m a b t * ν j t / ν b t) (hmk : m a k t = m a b t * ν k t / ν b t) :
    m a j t + m a k t = m a b t ∧ backwardRate ν m j a t = backwardRate ν m b a t ∧
      backwardRate ν m k a t = backwardRate ν m b a t := by
  have hb : ν b t ≠ 0 := hs ▸ (add_pos hj hk).ne'
  simp only [backwardRate, hmj, hmk]
  constructor
  · rw [← add_div, ← mul_add, ← hs, mul_div_cancel_right₀ _ hb]
  constructor <;> field_simp

/-- If `m j i t = a + b*t`, `ν j t = c + d*t`, `ν i t = p + q*t ≠ 0` and `q ≠ 0`,
then the backward rate `i → j` is `A + B*t + C/(p + q*t)`, with `B=b*d/q`,
`A=(a*d+b*c-p*B)/q` and `C=a*c-p*A`. The coefficients do not depend on `t`. -/
theorem backwardRate_affine {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (i j : ι) (a b c d p q : ℝ) (hq : q ≠ 0) :
    let B := b * d / q
    let A := (a * d + b * c - p * B) / q
    let C := a * c - p * A
    ∀ t, m j i t = a + b * t → ν j t = c + d * t → ν i t = p + q * t →
      ν i t ≠ 0 → backwardRate ν m i j t = A + B * t + C / (p + q * t) := by
  let B := b * d / q
  let A := (a * d + b * c - p * B) / q
  change ∀ t, _ → _ → _ → _ → backwardRate ν m i j t = A + B * t + (a * c - p * A) / _
  intro t hm hj hi hn
  rw [hi] at hn
  rw [backwardRate, hm, hj, hi, div_eq_iff hn, add_mul (A + B * t), div_mul_cancel₀ _ hn]
  dsimp [A, B]
  field_simp [hq]
  ring

/-- If `m j i t = a + b*t`, `ν j t = c + d*t`, and `ν i t = p ≠ 0`, then the
backward rate is `a*c/p + ((a*d+b*c)/p)*t + (b*d/p)*t²`. Its quadratic coefficient is
nonzero exactly when both numerator slopes are nonzero. -/
theorem backwardRate_const_size {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    {i j : ι} {a b c d p t : ℝ} (hm : m j i t = a + b * t) (hj : ν j t = c + d * t)
    (hi : ν i t = p) (hp : p ≠ 0) :
    backwardRate ν m i j t = a * c / p + ((a * d + b * c) / p) * t + (b * d / p) * t ^ 2 ∧
      (b * d / p ≠ 0 ↔ b ≠ 0 ∧ d ≠ 0) := by
  constructor
  · rw [backwardRate, hm, hj, hi]
    ring
  · simp [hp]

/-- Under the auxiliary `epochLaw` with fixed counts `l`, for measurable sets `Bₑ` the
vector `ηₑ(Bₑ)` has product Poisson law with means `∫_{Bₑ ∩ (τ,T]} max(hₑ,0) dx`, counting in
extended nonnegative reals. The family is finite and each channel rate `hₑ` is interval-integrable
between `τ` and `T`. After the first point these are not counts from an evolving genealogy. -/
theorem epochLaw_counts {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → ℝ → ℝ)
    (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) (τ T : ℝ)
    (hi : ∀ e, IntervalIntegrable (eventRate ν m l e) volume τ T)
    (B : Channel ι → Set ℝ) (hB : ∀ e, MeasurableSet (B e)) :
    (epochLaw ν m l τ T hi).map (fun η e => η e (B e)) = Measure.pi fun e =>
      (poissonMeasure ((epochIntensity (eventRate ν m l e) τ T) (B e)).toNNReal).map
        (Nat.cast : ℕ → ℝ≥0∞) := by
  let _ e := isFiniteMeasure_epochIntensity (hi e)
  rw [epochLaw, Measure.pi_map_pi (fun e => (Measure.measurable_coe (hB e)).aemeasurable)]
  simp_rw [MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure _ (hB _)]

/-- For channel `e` with rate `h`, fixed counts, `τ ≤ t`, positive sizes and
nonnegative emigration fractions on `[τ,∞)`, assume `h` is integrable on each `[τ,s]` there.
The uniform probability of `wait h τ ≤ t - τ` is `∫ x in τ..t, h x * exp (-∫ y in τ..x, h y)`;
the finite-time distribution need not exhaust unit mass. -/
theorem channel_wait_cdf {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (e : Channel ι) {τ t : ℝ} (hν : ∀ i s, τ ≤ s → 0 < ν i s)
    (hm : ∀ i j s, τ ≤ s → 0 ≤ m i j s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (eventRate ν m l e) volume τ s) (ht : τ ≤ t) :
    volume.real {u | wait (eventRate ν m l e) τ u ≤ ENNReal.ofReal (t - τ)} =
      ∫ s in τ..t, eventDensity (eventRate ν m l e) τ s := by
  let h := eventRate ν m l e
  have hp : ∀ s ≥ τ, 0 ≤ h s := fun s hs =>
    eventRate_nonneg (fun i => hν i s hs) (fun i j => hm i j s hs) l e
  have hc : {u | wait h τ u ≤ ENNReal.ofReal (t - τ)} =
      {u | ENNReal.ofReal (t - τ) < wait h τ u}ᶜ := by ext; simp
  have hcalc : (∫ s in τ..t, eventDensity h τ s) = 1 - survival h τ t :=
    integral_mul_exp_neg_integral (hi t ht)
  rw [hcalc]
  change volume.real {u | wait h τ u ≤ _} = _
  rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (measurable_wait h τ)),
    measureReal_def, volume_wait_gt hp hi ht, survival, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- On the closed segment between `u` and `v`, suppose the reversed forward fraction and
sizes are `a+b*x`, `c+d*x`, `p+q*x`, with `q ≠ 0` and positive denominator. Then the
integrated backward rate is `F(v)-F(u)`, where `B=b*d/q`, `A=(a*d+b*c-p*B)/q`, `C=a*c-p*A`
and `F(x)=A*x+B*x²/2+(C/q)*log(p+q*x)`. The integral uses the orientation `u..v`. -/
theorem integral_backwardRate_affine {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (i j : ι) (a b c d p q u v : ℝ) (hq : q ≠ 0)
    (hm : ∀ x ∈ uIcc u v, m j i x = a + b * x) (hj : ∀ x ∈ uIcc u v, ν j x = c + d * x)
    (hi : ∀ x ∈ uIcc u v, ν i x = p + q * x) (hp : ∀ x ∈ uIcc u v, 0 < p + q * x) :
    let B := b * d / q
    let A := (a * d + b * c - p * B) / q
    let C := a * c - p * A
    let F := fun x => A * x + B * x ^ 2 / 2 + C / q * Real.log (p + q * x)
    (∫ x in u..v, backwardRate ν m i j x) = F v - F u := by
  apply (intervalIntegral.integral_congr _).trans
    (intervalIntegral.integral_affine_reciprocal _ _ _ p q u v hq hp)
  intro x hx
  exact backwardRate_affine ν m i j a b c d p q hq x (hm x hx) (hj x hx) (hi x hx)
    ((hi x hx).trans_ne (hp x hx).ne')

/-- On the closed segment between `u` and `v`, suppose `m j i x=a+b*x`, `ν j x=c+d*x`,
and `ν i x=p ≠ 0`. Then the oriented integral of the backward rate is `F(v)-F(u)` for
`F(x)=(a*c/p)*x+((a*d+b*c)/p)*x²/2+(b*d/p)*x³/3`. No nonzero slope is required. -/
theorem integral_backwardRate_const_size {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (i j : ι) (a b c d p u v : ℝ) (hp : p ≠ 0)
    (hm : ∀ x ∈ uIcc u v, m j i x = a + b * x) (hj : ∀ x ∈ uIcc u v, ν j x = c + d * x)
    (hi : ∀ x ∈ uIcc u v, ν i x = p) :
    let F := fun x => a * c / p * x + ((a * d + b * c) / p) * x ^ 2 / 2 + b * d / p * x ^ 3 / 3
    (∫ x in u..v, backwardRate ν m i j x) = F v - F u := by
  apply (intervalIntegral.integral_congr _).trans (intervalIntegral.integral_quadratic _ _ _ u v)
  intro x hx
  exact (backwardRate_const_size (hm x hx) (hj x hx) (hi x hx) hp).1

/-- At age `t`, if the receiving size `ν i t` is positive then
`backwardRate ν m i j t * ν i t = m j i t * ν j t`: backward intensity times the recipient's
size equals the opposite forward emigration fraction times its source size. -/
theorem backwardRate_balance {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ)
    (i j : ι) (t : ℝ) (hi : 0 < ν i t) :
    backwardRate ν m i j t * ν i t = m j i t * ν j t :=
  div_mul_cancel₀ _ hi.ne'

/-- With a common forward emigration fraction from both daughter labels, a lineage's backward
rates to these labels sum to the rate for the unsplit parent of their combined size. -/
theorem backwardRate_split_sum {ι : Type*} {ν : ι → ℝ → ℝ} {m : ι → ι → ℝ → ℝ}
    (i j k parent : ι) (t : ℝ) (hν : ν parent t = ν j t + ν k t)
    (hj : m j i t = m parent i t) (hk : m k i t = m parent i t) :
    backwardRate ν m i j t + backwardRate ν m i k t = backwardRate ν m i parent t := by
  simp only [backwardRate, hj, hk, hν, mul_add, add_div]

/-- For `τ ≤ T`, fixed counts and finitely many labels, suppose that sizes are
positive and emigration fractions nonnegative from `τ` onwards and every channel rate is
integrable on each `[τ,s]`, `s ≥ τ`. The probability of zero points in every channel of the
auxiliary Poisson law on `(τ,T]` equals the probability that the independent uniform-clock
minimum exceeds `T - τ`. This equates event probabilities, not coupled trajectories. -/
theorem epochLaw_zero_eq_race {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ) {τ T : ℝ} (hT : τ ≤ T)
    (hν : ∀ i s, τ ≤ s → 0 < ν i s) (hm : ∀ i j s, τ ≤ s → 0 ≤ m i j s)
    (hi : ∀ e s, τ ≤ s → IntervalIntegrable (eventRate ν m l e) volume τ s) :
    epochLaw ν m l τ T (fun e => hi e T hT) {η | ∀ e, η e univ = 0} =
      volume {u | ENNReal.ofReal (T - τ) < nextWait (eventRate ν m l) τ u} := by
  have hp : ∀ e s, τ ≤ s → 0 ≤ eventRate ν m l e s := fun e s hs =>
    eventRate_nonneg (fun i => hν i s hs) (fun i j => hm i j s hs) l e
  let _ e := isFiniteMeasure_epochIntensity (hi e T hT)
  rw [epochLaw, volume_nextWait_gt hp hi hT]
  have he : {η : Channel ι → Measure ℝ | ∀ e, η e univ = 0} =
      univ.pi (fun _ => {ζ | ζ univ = 0}) := by ext; simp
  rw [he, Measure.pi_pi]
  simp_rw [poisson_zero_eq_wait_tail (hp _) (hi _) hT, volume_wait_gt (hp _) (hi _) hT, survival]
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  exact fun _ _ => (Real.exp_pos _).le

/-- A change of time unit multiplies ages and scaled sizes by `c`, divides emigration
fractions per time unit by `c`, and divides both kinds of event rate by `c`. -/
theorem eventRate_rescale {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (e : Channel ι) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    eventRate (fun i s => c * ν i (s / c)) (fun i j s => m i j (s / c) / c) l e (t * c) =
      eventRate ν m l e t / c := by
  rcases e with i | ⟨⟨i, j⟩, _⟩
  · simp [eventRate, hc.ne', div_mul_eq_div_div_swap]
  · simp only [eventRate, backwardRate, mul_div_cancel_right₀ _ hc.ne']
    field_simp [hc.ne']

/-- With two lineages in `i`, assume `ν i x > 0` for `x ≥ τ` and `1 / ν i` is
integrable on every `[τ,s]` there. For `t ≥ τ`, let `S = exp (-∫ x in τ..t, 1 / ν i x)`.
The probability of no event by `t` for this pair clock alone is `ofReal S`; its finite-event
density at `t` is `S / ν i t`. Other channels are not conditioned on here. -/
theorem pair_coalescence_law {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (i : ι) (hl : l i = 2) {τ t : ℝ} (ht : τ ≤ t) (hν : ∀ s ≥ τ, 0 < ν i s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (fun x => (ν i x)⁻¹) volume τ s) :
    let h := eventRate ν m l (.inl i)
    volume {u | ENNReal.ofReal (t - τ) < wait h τ u} =
      ENNReal.ofReal (Real.exp (-(∫ x in τ..t, (ν i x)⁻¹))) ∧
    eventDensity h τ t = (ν i t)⁻¹ * Real.exp (-(∫ x in τ..t, (ν i x)⁻¹)) := by
  have he : eventRate ν m l (.inl i) = fun s => (ν i s)⁻¹ := by
    funext s
    simp [eventRate, hl, one_div]
  simp only [he]
  exact ⟨volume_wait_gt (fun s hs => (inv_pos.mpr (hν s hs)).le) hi ht, rfl⟩

/-- With one lineage in `i` and `i ≠ j`, let `h(x) = m j i x * ν j x / ν i x`.
Assume positive sizes and `m j i ≥ 0` on `[τ,∞)`, and integrability of `h` on every `[τ,s]`
there. At `t ≥ τ`, this directed clock alone survives with probability `ofReal S`, where
`S = exp (-∫ x in τ..t, h x)`; its finite-event density is `h(t) * S`. -/
theorem lineage_migration_law {ι : Type*} (ν : ι → ℝ → ℝ) (m : ι → ι → ℝ → ℝ) (l : ι → ℕ)
    (i j : ι) (hij : i ≠ j) (hl : l i = 1) {τ t : ℝ} (ht : τ ≤ t)
    (hν : ∀ k s, τ ≤ s → 0 < ν k s) (hm : ∀ s ≥ τ, 0 ≤ m j i s)
    (hi : ∀ s ≥ τ, IntervalIntegrable (backwardRate ν m i j) volume τ s) :
    let h := eventRate ν m l (.inr ⟨(i, j), hij⟩)
    volume {u | ENNReal.ofReal (t - τ) < wait h τ u} =
      ENNReal.ofReal (Real.exp (-(∫ x in τ..t, backwardRate ν m i j x))) ∧
    eventDensity h τ t =
      backwardRate ν m i j t * Real.exp (-(∫ x in τ..t, backwardRate ν m i j x)) := by
  have he : eventRate ν m l (.inr ⟨(i, j), hij⟩) = backwardRate ν m i j := by
    funext s
    simp [eventRate, hl]
  simp only [he]
  exact ⟨volume_wait_gt (fun s hs => div_nonneg (mul_nonneg (hm s hs) (hν j s hs).le)
    (hν i s hs).le) hi ht, rfl⟩

end Domains.Biology.PopulationGenetics.Coalescent.AncestralHazards
