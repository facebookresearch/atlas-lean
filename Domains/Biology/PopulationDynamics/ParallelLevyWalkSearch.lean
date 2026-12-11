/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.IndependentSearch
public import MathlibExt.Probability.LazyPowerLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Parallel Lévy walks in the square lattice

At positive radius `d`, the four quarter turns of `(d-j,j)`, `0 ≤ j < d`, enumerate the shell
without repeating its corners. In that quadrant the segment meets layer `i` at height `i*j/d`.
At an integer height `y` on that layer, squared Euclidean error is `2*(y-i*j/d)^2`. Thus one
rounds to the nearest integer, breaking exact ties uniformly. Consecutive rounded heights differ
by zero or one: the slope is strictly less than one, and at slope zero there are no ties.
Independent fair tie bits give each direct path the same number of preimages (bits at nonties
are ignored). Sampling a fresh phase and translating subsequent offsets by the phase endpoint
preserves *all* intermediate visits; it does not replace a walk by its endpoint flight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ParallelLevyWalk

local notation "Site" => ℤ × ℤ

/-- **Positive jump-phase trace.** For distance `d = n + 1`, quarter turn `q`, second endpoint
coordinate `j < d` before rotation, and one Boolean tie breaker per step, return the `d`
successive offsets from the phase start. At step `i = 1,…,d`, round `i*j/d` to the nearest
integer `y` (up on a tie precisely for a true bit) and rotate `(i-y,y)` by `q` quarter turns.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Definitions 3.1 and 3.4; quadrant coordinates for the direct paths derived here. -/
def directTrace (n : ℕ) (q : Fin 4) (j : Fin (n + 1)) (bits : Fin (n + 1) → Bool) :
    List (ℤ × ℤ) :=
  List.ofFn fun h : Fin (n + 1) =>
    let i := h.val + 1
    let m := i * j.val
    let r := 2 * (m % (n + 1))
    let y := m / (n + 1) + if n + 1 < r ∨ (r = n + 1 ∧ bits h = true) then 1 else 0
    let x := (i : ℤ) - y
    match q.val with
    | 0 => (x, y)
    | 1 => (-(y : ℤ), x)
    | 2 => (-x, -(y : ℤ))
    | _ => (y, -x)

/-- Every positive phase with arbitrary quarter turn, endpoint index and tie bits lasts exactly
`n + 1` time steps, counting intermediate sites and the endpoint but not the starting site.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.4. -/
@[simp] theorem length_directTrace (n : ℕ) (q : Fin 4) (j : Fin (n + 1))
    (bits : Fin (n + 1) → Bool) : (directTrace n q j bits).length = n + 1 := by
  simp [directTrace]

/-- **Conditional phase law.** Given a natural distance `d`, a zero draw produces the one-step
trace `[0]`. At positive distance select a quarter, an endpoint in that quarter, and `d` fair bits
jointly uniformly, then return the corresponding direct trace of length `d`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.4. -/
noncomputable def phaseOfLength (d : ℕ) : PMF (List Site) := by
  let fair (A : Type) [Fintype A] [Nonempty A] : PMF A :=
    PMF.ofFintype (fun _ => (Fintype.card A : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))
  exact match d with
    | 0 => PMF.pure [0]
    | n + 1 => (fair (Fin 4 × Fin (n + 1) × (Fin (n + 1) → Bool))).map
        fun c => directTrace n c.1 c.2.1 c.2.2

/-- **Law of one relative phase.** For `a > 1`, draw the distance from the lazy power law and
then sample its conditional direct trace. For `a ≤ 1` always take one holding step.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.4. -/
noncomputable def phase (a : ℝ) : PMF (List Site) :=
  if ha : 1 < a then (lazyPowerLaw a ha).bind phaseOfLength else PMF.pure [0]

/-- For real `a` and natural `n`, the law of the time-ordered positions after the successive
unit steps in the first `n` independent phases from the origin. The origin at time zero is not
listed. Each later phase is translated by the previous endpoint. For `a ≤ 1` all positions are zero.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.4. -/
noncomputable def history (a : ℝ) : ℕ → PMF (List Site)
  | 0 => PMF.pure []
  | n + 1 => (phase a).bind fun p => (history a n).map fun rest =>
      p ++ rest.map (fun x => p.getLastD 0 + x)

/-- For real `a`, lattice target `z` and natural `t`, the Boolean observation of whether `z`
appears among the origin and the first `t` unit steps. Sampling `t` phases suffices since even
a zero jump consumes one step. For `a ≤ 1` the walk stays at zero.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.7. -/
noncomputable def trial (a : ℝ) (z : Site) (t : ℕ) : PMF Bool :=
  (history a t).map fun xs => decide (z ∈ (0 :: xs.take t))

/-- **Single-walker hit probability by a deadline.** For real exponent `a > 1`, lattice target
`z`, and natural deadline `t`, this is the probability that the origin or one of the first `t`
unit-step positions equals `z`, drawing fresh independent phases. A zero jump consumes one step.
For totality at `a ≤ 1` the process stays at the origin.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Definitions 3.3, 3.4 and 3.7. -/
noncomputable def hitBy (a : ℝ) (z : ℤ × ℤ) (t : ℕ) : ℝ :=
  (trial a z t).toMeasure.real {true}

/-- **Parallel miss probability.** For `k` independent walks with common real exponent `a > 1`
starting at zero, lattice target `z` and natural deadline `t`, this is the product-law probability
that no walk visits `z` by `t`. There is no success with zero walks; for `a ≤ 1` each walk stays
at zero.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, Def. 3.7. -/
noncomputable def parallelMiss (a : ℝ) (z : ℤ × ℤ) (t k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => (trial a z t).toMeasure).real {x | ∀ i, x i ∉ ({true} : Set Bool)}

/-- For every real exponent `a`, lattice target `z` and natural deadline `t`, `k` independent
walks all miss by `t` with probability `(1 - hitBy a z t)^k`. This includes the holding-process
extension for `a ≤ 1` and the empty team.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 1.4 and §4.5. -/
theorem parallelMiss_eq (a : ℝ) (z : ℤ × ℤ) (t k : ℕ) :
    parallelMiss a z t k = (1 - hitBy a z t) ^ k :=
  independent_miss_probability _ (measurableSet_singleton true) k

/-- For real exponent `a`, target `z` and natural deadline `t`, if a lower bound `p` holds for
one walk's hit probability, then `k` independent walks miss with probability at most `exp(-kp)`.
This includes `k = 0` and the holding-process extension for `a ≤ 1`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 1.4 and §4.5. -/
theorem parallelMiss_le_of_hitBy_ge (a : ℝ) (z : ℤ × ℤ) (t k : ℕ) {p : ℝ}
    (hp : p ≤ hitBy a z t) : parallelMiss a z t k ≤ Real.exp (-((k : ℝ) * p)) := by
  refine (independent_miss_le_exp _ (measurableSet_singleton true) k).trans ?_
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)))

private theorem measurable_countable_sum {I : Type*} [Countable I] (g : I → ℝ → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) : Measurable fun a => ∑' i, g i a := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s : Finset I => s.measurable_fun_sum fun i _ => hg i

private theorem measurable_phase_mass (xs : List Site) : Measurable fun a => phase a xs := by
  let w (j : ℕ) (a : ℝ) := ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ a)⁻¹)
  have hw (j : ℕ) : Measurable (w j) := by dsimp [w]; fun_prop
  let mass (a : ℝ) : ℕ → ℝ≥0∞
    | 0 => 2⁻¹
    | j + 1 => (2 : ℝ≥0∞)⁻¹ * (w j a / ∑' i, w i a)
  have hm (d : ℕ) : Measurable fun a => mass a d := by
    cases d with
    | zero => exact measurable_const
    | succ j => exact measurable_const.mul ((hw j).div (measurable_countable_sum w hw))
  have eq : (fun a => phase a xs) = fun a => if 1 < a then
      ∑' d, mass a d * phaseOfLength d xs else PMF.pure [0] xs := by
    funext a
    by_cases ha : 1 < a
    · simp only [phase, dite_eq_left ha, ite_eq_left ha, PMF.bind_apply]
      apply tsum_congr
      intro d
      cases d <;> rfl
    · simp [phase, ha]
  rw [eq]
  exact Measurable.ite measurableSet_Ioi
    (measurable_countable_sum _ fun d => (hm d).mul measurable_const) measurable_const

private theorem measurable_mapped_mass {X Y : Type*} [Countable X]
    (p : ℝ → PMF X) (h : ∀ x, Measurable fun a => p a x) (g : X → Y) (y : Y) :
    Measurable fun a => (p a |>.map g) y := by
  classical
  simp only [PMF.map_apply]
  apply measurable_countable_sum
  intro x
  by_cases hx : y = g x <;> simp [hx, h]

private theorem measurable_history_mass (n : ℕ) :
    ∀ xs, Measurable fun a => history a n xs := by
  induction n with
  | zero => exact fun _ => measurable_const
  | succ n ih =>
    intro xs
    simp only [history, PMF.bind_apply]
    exact measurable_countable_sum _ fun p => (measurable_phase_mass p).mul
      (measurable_mapped_mass (fun a => history a n) ih _ xs)

/-- For each lattice target `z` and natural deadline `t`, the one-walk hit probability is a
Borel measurable function of the real exponent, including its holding-process extension at `a ≤ 1`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
§1.2.3; measurability for the random-exponent mixture derived here. -/
theorem measurable_hitBy (z : Site) (t : ℕ) : Measurable fun a => hitBy a z t := by
  simp only [hitBy, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.measurable_toReal.comp
    (measurable_mapped_mass (fun a => history a t) (measurable_history_mass t) _ true)

/-- **Random-exponent parallel miss probability.** Each of `k` independent walks first samples
its own exponent uniformly from `(2,3)` and keeps it for the whole trajectory. For a target `z`
and natural deadline `t`, the common marginal miss probability is the integral over this
unit-length interval of `1 - hitBy a z t`; the probability that all miss is its `k`-th power.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, §1.2.3. -/
noncomputable def randomMiss (z : ℤ × ℤ) (t k : ℕ) : ℝ :=
  (∫ a in Set.Ioo (2 : ℝ) 3, 1 - hitBy a z t) ^ k

/-- For any lattice target and natural deadline, the one-walk success probability is integrable
in the exponent on `(2,3)` for Lebesgue measure. In particular exponent mixing does not invoke
the convention for the integral of a nonintegrable function.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
§1.2.3; integrability derived here from measurability and the probability bound. -/
theorem integrableOn_hitBy (z : Site) (t : ℕ) :
    IntegrableOn (fun a => hitBy a z t) (Set.Ioo (2 : ℝ) 3) := by
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (2 : ℝ) 3) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  apply h.mono' (measurable_hitBy z t).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_of_nonneg (show 0 ≤ hitBy a z t from ENNReal.toReal_nonneg)]
  exact measureReal_le_one

/-- Suppose `2 ≤ u ≤ v ≤ 3` and every exponent in `(u,v)` hits the lattice target `z` by the
natural deadline `t` with probability at least `p`. When `k` walkers sample independently uniform
exponents from `(2,3)`, the probability that all miss is at most `exp(-k (v-u) p)`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
§7, proof of Theorem 7.1; marginalization over the good interval derived here. -/
theorem randomMiss_le_of_interval (z : Site) (t k : ℕ) {u v p : ℝ} (hu : 2 ≤ u)
    (huv : u ≤ v) (hv : v ≤ 3) (hp : ∀ a ∈ Set.Ioo u v, p ≤ hitBy a z t) :
    randomMiss z t k ≤ Real.exp (-((k : ℝ) * ((v - u) * p))) := by
  have hs : Set.Ioo u v ⊆ Set.Ioo (2 : ℝ) 3 := Set.Ioo_subset_Ioo hu hv
  have hi := integrableOn_hitBy z t
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (2 : ℝ) 3) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hsmall := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ioo
    (by simp [Real.volume_Ioo]) hp (hi.mono_set hs)
  have hmean : (v - u) * p ≤ ∫ a in Set.Ioo (2 : ℝ) 3, hitBy a z t := by
    refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      (Filter.Eventually.of_forall hs))
    simpa only [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
      smul_eq_mul] using hsmall
  rw [randomMiss, ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · exact integral_nonneg fun _ => sub_nonneg.mpr (show hitBy _ z t ≤ 1 from measureReal_le_one)
  · rw [integral_sub hconst hi, setIntegral_const]
    norm_num [measureReal_def, Real.volume_Ioo] at *
    linarith [Real.add_one_le_exp (-((v - u) * p))]

/-- **Tuned exponent.** For distance `ℓ > 1` and positive team size `k`, this is
`3 - log k / log ℓ + 5 log(log ℓ) / log ℓ`, extended to all real inputs by Lean's total log
and division.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Theorem 1.5(a). -/
noncomputable def tunedExponent (ℓ k : ℝ) : ℝ :=
  3 - Real.log k / Real.log ℓ + 5 * Real.log (Real.log ℓ) / Real.log ℓ

/-- At real distance `ℓ > 1` with `log(log ℓ) ≥ 1`, and real scale
`(log ℓ)⁶ ≤ s ≤ ℓ (log ℓ)⁴`, the entire interval from the tuned exponent at `s` to that
exponent plus `1/log ℓ` lies in `[2,3]`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 4.2(a) and §7; interval calculation derived here. -/
theorem tuned_window_endpoints {ℓ s : ℝ} (hl : 1 < ℓ) (hll : 1 ≤ Real.log (Real.log ℓ))
    (hs₁ : Real.log ℓ ^ 6 ≤ s) (hs₂ : s ≤ ℓ * Real.log ℓ ^ 4) :
    2 ≤ tunedExponent ℓ s ∧ tunedExponent ℓ s + 1 / Real.log ℓ ≤ 3 := by
  have hL := Real.log_pos hl
  have hs := (pow_pos hL 6).trans_le hs₁
  have h₁ := Real.log_le_log (pow_pos hL 6) hs₁
  have h₂ := Real.log_le_log hs hs₂
  rw [Real.log_pow] at h₁
  rw [Real.log_mul (zero_lt_one.trans hl).ne' (pow_pos hL 4).ne', Real.log_pow] at h₂
  norm_num at h₁ h₂
  constructor <;> unfold tunedExponent <;> field_simp [hL] <;> linarith

/-- If `ℓ > 1` and `k > 0` are real, the characteristic power `ℓ^(α-1)` at the tuned exponent
is exactly `ℓ² (log ℓ)⁵ / k`, before the additional logarithmic time slack in Theorem 1.5(a).

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
§4.5, proof of Corollary 4.2(a); identity derived here. -/
theorem rpow_tunedExponent_sub_one {ℓ k : ℝ} (hℓ : 1 < ℓ) (hk : 0 < k) :
    ℓ ^ (tunedExponent ℓ k - 1) = ℓ ^ 2 * Real.log ℓ ^ 5 / k := by
  have hlog := Real.log_pos hℓ
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hℓ), tunedExponent]
  have h : Real.log ℓ * (3 - Real.log k / Real.log ℓ +
      5 * Real.log (Real.log ℓ) / Real.log ℓ - 1) =
      2 * Real.log ℓ + 5 * Real.log (Real.log ℓ) - Real.log k := by
    field_simp [hlog.ne']
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hk]
  change Real.exp ((2 : ℕ) * Real.log ℓ) * Real.exp ((5 : ℕ) * Real.log (Real.log ℓ)) / k = _
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hℓ), Real.exp_log hlog]

/-- For real `ℓ > 1` and `k > 0` there is precisely one real solution `a` of the power balance
`ℓ^(3-a) = k`: it is `3 - log k / log ℓ`. This is uniqueness of the balancing equation, not
uniqueness of a minimizer of a random hitting time.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollary 4.2; the power balance is derived here. -/
theorem exponent_balance_iff {ℓ k : ℝ} (hℓ : 1 < ℓ) (hk : 0 < k) (a : ℝ) :
    ℓ ^ (3 - a) = k ↔ a = 3 - Real.log k / Real.log ℓ := by
  have hl := Real.log_pos hℓ
  constructor
  · intro h
    have he := congrArg Real.log h
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hℓ), Real.log_exp] at he
    field_simp [hl.ne']
    nlinarith
  · intro h
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hℓ), h]
    have he : Real.log ℓ * (3 - (3 - Real.log k / Real.log ℓ)) = Real.log k := by
      field_simp [hl.ne']
      ring
    rw [he, Real.exp_log hk]

/-- **Amplifying a uniform single-walk estimate.** Suppose `a(n)` is the exponent, `t(n)` the
natural deadline and `f(n)` eventually positive. For some `c > 0`, suppose every target at
Manhattan radius `n` has one-walk success at least `c/f(n)` for all sufficiently large `n`.
If for every `B > 0` eventually `k(n) ≥ B f(n) log n`, then for every `A > 0` eventually all
such targets have `k(n)`-walk miss probability at most `exp(-A log n)` by the same deadline.
The statement includes the holding-process extension outside `a(n) > 1`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
Corollaries 4.4(a) and 5.3(a); common independence argument derived here. -/
theorem parallel_overwhelming_of_single (a f : ℕ → ℝ) (t k : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n in Filter.atTop, 0 < f n)
    (hhit : ∀ᶠ n in Filter.atTop, ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = n →
      c / f n ≤ hitBy (a n) z (t n))
    (hk : ∀ B : ℝ, 0 < B → ∀ᶠ n in Filter.atTop, B * (f n * Real.log n) ≤ k n)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n in Filter.atTop, ∀ z : ℤ × ℤ, z.1.natAbs + z.2.natAbs = n →
      parallelMiss (a n) z (t n) (k n) ≤ Real.exp (-(A * Real.log n)) := by
  filter_upwards [hf, hhit, hk (A / c) (div_pos hA hc)] with n hn hh hK
  intro z hz
  refine (parallelMiss_le_of_hitBy_ge _ z _ _ (hh z hz)).trans (Real.exp_le_exp.mpr ?_)
  apply neg_le_neg
  calc
    A * Real.log n = (A / c * (f n * Real.log n)) * (c / f n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (div_pos hc hn).le

/-- If a square-lattice trajectory starts at zero and each unit of time changes its position
by Manhattan distance at most one (pauses allowed), its Manhattan radius at time `t` is at most
`t`. In particular it cannot find a target of radius `ℓ` before `ℓ` steps.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
§5, immediately after Corollary 5.3. -/
theorem radius_le_time (w : ℕ → Site) (hzero : w 0 = 0) (hstep : ∀ i,
    ((w (i + 1)).1 - (w i).1).natAbs + ((w (i + 1)).2 - (w i).2).natAbs ≤ 1) (t : ℕ) :
    (w t).1.natAbs + (w t).2.natAbs ≤ t := by
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    have hx := Int.natAbs_add_le ((w (t + 1)).1 - (w t).1) (w t).1
    have hy := Int.natAbs_add_le ((w (t + 1)).2 - (w t).2) (w t).2
    rw [sub_add_cancel] at hx hy
    have hs := hstep t
    omega

/-- **Worst-case target, without independence or target advice.** Fix a probability space and
any `k` walkers' measurable positions for `t+1` observation times, before choosing the target.
For every positive integer `L` some lattice target of Manhattan radius between `L` and `3L`
(exclusive upper bound) has hit probability at most `k(t+1)/L²`. Thus a constant success
guarantee throughout this annulus costs order `L²/k` observations in time per walker.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, §1.2.3,
comparison following (2); finite square-counting version derived here. -/
theorem exists_hard_target {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L k t : ℕ) (hL : 0 < L) (pos : Fin k × Fin (t + 1) → Ω → Site)
    (hm : ∀ i, Measurable (pos i)) :
    ∃ z : Site, L ≤ z.1.natAbs + z.2.natAbs ∧ z.1.natAbs + z.2.natAbs < 3 * L ∧
      μ.real (⋃ i, pos i ⁻¹' {z}) ≤ (k : ℝ) * (t + 1) / (L : ℝ) ^ 2 := by
  classical
  let e : Fin L × Fin L ↪ Site :=
    ⟨fun p => (((L + p.1.val : ℕ) : ℤ), (p.2.val : ℤ)), by
      intro x y h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      apply Prod.ext <;> apply Fin.ext <;> simp_all⟩
  let s := Finset.univ.map e
  have hs : s.Nonempty := ⟨e (⟨0, hL⟩, ⟨0, hL⟩), Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨z, hz, hp⟩ := exists_target_hit_le μ s hs pos
    (fun i x _ => hm i (measurableSet_singleton x))
  obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_map.mp hz
  refine ⟨e (x, y), ?_, ?_, ?_⟩
  · change L ≤ (L + x.val) + y.val
    omega
  · change (L + x.val) + y.val < 3 * L
    omega
  · simpa [s, Fintype.card_prod, pow_two] using hp

end ParallelLevyWalk
