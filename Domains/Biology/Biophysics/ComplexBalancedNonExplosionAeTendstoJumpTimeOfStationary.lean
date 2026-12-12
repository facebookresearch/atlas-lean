/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Domains.Biology.Dynamics.StochasticCRNRegeneration


/-!
# Stationary distributions with summable exit rates prevent explosion

For rates satisfying Condition 1 (nonnegative rates, summable off-diagonal rows and columns
bounded above), a probability weight solving the stationary forward equation with summable
weighted exit rates makes the jump–hold chain with kernel `jumpProb q` and holding rate
`holdRate q` non-explosive from every state in the weight's support. The proof uses the Abel
functional with constant observable one.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Section 3, Condition 1, equation (13), Theorem 2 (arXiv:1708.09356).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open MathlibExt.Biology.Dynamics MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

variable {σ : Type*} [DecidableEq σ]

/-- The total jump rate `q(x) = ∑_{y ≠ x} q(x, y)`. -/
noncomputable def totalRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  ∑' y, if y = x then 0 else q x y

/-- The holding rate: the total rate, or `1` when the total rate is `0`. When the off-diagonal row
`y ↦ q x y` is nonnegative and summable, a zero total means that `x` is absorbing, and the `1` is
a fictitious self-loop. In general a zero total need not mean that: a row that is not summable has
total `0`, and real entries such as `1` and `-1` cancel. -/
noncomputable def holdRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  if totalRate q x = 0 then 1 else totalRate q x

/-- The jump quotients of the rates: `q(x, y)/q(x)` for `y ≠ x`, and staying put (`1` at `y = x`,
`0` elsewhere) when the total rate `q(x)` is `0`. When the off-diagonal row `y ↦ q x y` is
nonnegative and summable, they are the transition probabilities of the jump chain. In general they
are raw quotients: for a row with off-diagonal entries `2` and `-1` the total is `1` and one
quotient is `-1`. -/
noncomputable def jumpProb (q : σ → σ → ℝ) (x y : σ) : ℝ :=
  if totalRate q x = 0 then (if y = x then 1 else 0)
  else (if y = x then 0 else q x y / totalRate q x)

private theorem totalRate_nonneg {σ : Type*} [DecidableEq σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (x : σ) : 0 ≤ totalRate q x := by
  exact tsum_nonneg fun y => by split_ifs <;> simp_all

private theorem holdRate_pos {σ : Type*} [DecidableEq σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (x : σ) : 0 < holdRate q x := by
  unfold holdRate
  split_ifs with h
  · exact zero_lt_one
  · exact lt_of_le_of_ne (totalRate_nonneg hq x) (Ne.symm h)

private theorem summable_weight_holdRate {σ : Type*} [DecidableEq σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y) {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x) (hπ1 : HasSum π 1)
    (h13 : Summable fun x => π x * totalRate q x) : Summable fun x => π x * holdRate q x := by
  refine (h13.add hπ1.summable).of_nonneg_of_le
    (fun x => mul_nonneg (hπ x) (holdRate_pos hq x).le) ?_
  intro x
  unfold holdRate
  split_ifs with h
  · simp [h]
  · exact le_add_of_nonneg_right (hπ x)

private theorem weight_jumpProb {σ : Type*} [DecidableEq σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y) (π : σ → ℝ) (x y : σ) :
    π x * holdRate q x * jumpProb q x y =
      (if x = y then 0 else π x * q x y) +
        (if x = y then (if totalRate q y = 0 then π y else 0) else 0) := by
  by_cases hxy : x = y
  · subst y
    by_cases hr : totalRate q x = 0 <;> simp [holdRate, jumpProb, hr]
  · have hyx : y ≠ x := Ne.symm hxy
    by_cases hr : totalRate q x = 0
    · have hle := (hsum x).le_tsum y (fun z _ => by split_ifs <;> simp_all)
      have hqxy : q x y = 0 := by
        change (if y = x then 0 else q x y) ≤ totalRate q x at hle
        rw [ite_eq_right hyx, hr] at hle
        exact le_antisymm hle (hq x y)
      simp [holdRate, jumpProb, hr, hxy, hyx, hqxy]
    · simp only [holdRate, hr, ite_false, jumpProb, hyx, hxy, add_zero]
      field_simp

private theorem balance_holdRate {σ : Type*} [DecidableEq σ] {q : σ → σ → ℝ}
    (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y) {π : σ → ℝ}
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (y : σ) : HasSum (fun x => π x * holdRate q x * jumpProb q x y) (π y * holdRate q y) := by
  have h := (hfwd y).add (hasSum_ite_eq y (if totalRate q y = 0 then π y else 0))
  have hvalue : π y * totalRate q y + (if totalRate q y = 0 then π y else 0) =
      π y * holdRate q y := by
    unfold holdRate
    split_ifs with hr <;> simp [hr]
  rw [hvalue] at h
  exact h.congr_fun fun x => weight_jumpProb hq hsum π x y

open Finset StochasticCRNRegeneration

private theorem abelSum_le_of_jumpTime_le {σ : Type*} (r : σ → ℝ)
    (hr : ∀ x, 0 < r x) (x : σ) {ω : ℕ → (σ → σ) × ℝ} (hE : ∀ k, 0 ≤ (ω k).2)
    (B : ℝ) (hB : ∀ n, JumpHold.jumpTime r x ω n ≤ B) :
    StochasticCRNRegeneration.abelSum r (fun _ => 1) 1 x ω ≤
      ENNReal.ofReal (1 - Real.exp (-B)) := by
  set t : ℕ → ℝ := fun k => Real.exp (-JumpHold.jumpTime r x ω k)
  have hdec : ∀ k, t (k + 1) ≤ t k := fun k =>
    Real.exp_le_exp.mpr (neg_le_neg ((jumpTime_mono hr hE) (Nat.le_succ k)))
  unfold abelSum
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hterm : ∀ k,
      ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal
        (Real.exp (-(1 * JumpHold.jumpTime r x ω k)) *
          (1 - Real.exp (-(1 * JumpHold.holdingTime r x ω k)))) =
        ENNReal.ofReal (t k - t (k + 1)) := by
    intro k
    simp only [ENNReal.ofReal_one, one_mul]
    congr 1
    simp only [t, jumpTime_succ, neg_add, Real.exp_add]
    ring
  simp only [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sub_nonneg.mpr (hdec k)), sum_range_sub']
  apply ENNReal.ofReal_le_ofReal
  have h0 : t 0 = 1 := by simp [t, JumpHold.jumpTime]
  have hn : Real.exp (-B) ≤ t n := Real.exp_le_exp.mpr (neg_le_neg (hB n))
  rw [h0]
  exact sub_le_sub_left hn 1

private theorem ae_nonexplosion_of_balanced {σ : Type*} [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] (r : σ → ℝ) (hr : ∀ x, 0 < r x) (P : σ → PMF σ)
    (w : σ → ℝ≥0∞) (hw : ∑' x, w x ≠ ⊤)
    (hbal : ∀ y, ∑' x, w x * ENNReal.ofReal (r x) * P x y =
      w y * ENNReal.ofReal (r y))
    (hfin : ∑' x, w x * ENNReal.ofReal (r x) ≠ ⊤) (x₀ : σ) (hx₀ : w x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime r x₀ ω) atTop atTop := by
  let A : σ → ℝ≥0∞ := fun x =>
    ∫⁻ ω, abelSum r (fun _ => 1) 1 x ω ∂JumpHold.inputMeasure P
  have hA : ∀ x, A x ≤ 1 := fun x => by
    calc A x ≤ ∫⁻ _, 1 ∂JumpHold.inputMeasure P := lintegral_mono_ae (by
          filter_upwards [JumpHold.ae_clock_nonneg P] with ω hE
          exact abelSum_le_one r (fun _ => 1) zero_le_one hr (fun _ => le_rfl) x hE)
      _ = 1 := by simp
  have hsum : ∑' x, w x * A x = ∑' x, w x := by
    simpa only [ENNReal.ofReal_one, mul_one] using
      tsum_mul_lintegral_abelSum P r (fun _ => 1) hr (fun _ => le_rfl) zero_lt_one w hbal hfin
  have hpoint : A x₀ = 1 := by
    by_contra hne
    have hwx : w x₀ ≠ ⊤ := ne_top_of_tsum_ne_top hw x₀
    have hlt : w x₀ * A x₀ < w x₀ := by
      simpa only [mul_comm, one_mul, mul_one] using
        ENNReal.mul_lt_mul_left hx₀ hwx (lt_of_le_of_ne (hA x₀) hne)
    have hle : ∀ x, w x * A x ≤ w x := fun x => by
      simpa only [mul_one] using mul_le_mul_right (hA x) (w x)
    have hstrict := ENNReal.tsum_lt_tsum (by rw [hsum]; exact hw) hle hlt
    exact (ne_of_lt hstrict) hsum
  have hAE : (fun ω => abelSum r (fun _ => 1) 1 x₀ ω) =ᵐ[JumpHold.inputMeasure P] fun _ => 1 := by
    have hle : (fun ω => abelSum r (fun _ => 1) 1 x₀ ω) ≤ᵐ[JumpHold.inputMeasure P] fun _ => 1 := by
      filter_upwards [JumpHold.ae_clock_nonneg P] with ω hE
      exact abelSum_le_one r (fun _ => 1) zero_le_one hr (fun _ => le_rfl) x₀ hE
    exact (lintegral_eq_iff_ae_eq_of_ae_le (by change A x₀ ≠ ⊤; rw [hpoint]; simp)
      aemeasurable_const hle).mp (by simpa using hpoint)
  filter_upwards [hAE, JumpHold.ae_clock_nonneg P] with ω hω hE
  apply (jumpTime_mono hr hE).tendsto_atTop_atTop
  intro B
  by_contra h
  have hB : ∀ n, JumpHold.jumpTime r x₀ ω n ≤ B :=
    fun n => le_of_lt (not_le.mp (fun hn => h ⟨n, hn⟩))
  have hle := abelSum_le_of_jumpTime_le r hr x₀ hE B hB
  rw [hω] at hle
  exact (not_lt_of_ge hle) (ENNReal.ofReal_lt_one.mpr (by linarith [Real.exp_pos (-B)]))

/-- **A stationary weight with integrable rates prevents explosion** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 2). Let `σ` be countable with measurable singletons and let the rates
`q` satisfy Condition 1: `q x y ≥ 0`; for every `x` the off-diagonal rates `y ↦ q x y` are
summable; and for every `x`, `y ↦ q y x` is bounded above. Let `π` be a probability distribution
(`π x ≥ 0`, `∑ π = 1`) that is a constant solution of the forward equation: for every `x`, the
family `y ↦ π y q y x` (`y ≠ x`) is summable with sum `π x q(x)`; and assume `x ↦ π x q(x)` is
summable. Let `P` be the jump kernel of the rates (`P x y = q(x, y)/q(x)` for `y ≠ x`, and
`P x x = 1` at an absorbing state, `jumpProb q`), and run the jump–hold chain
`StochasticCRNNonExplosion.JumpHold` with this kernel and holding rate `holdRate q` (the total
rate `q(x)`, padded to `1` at an absorbing state by a fictitious self-loop, so that the jump
times count jump–hold clock epochs, which diverge almost surely even from an absorbing state).
Then from every initial state `x₀` in the support of `π` (`π x₀ ≠ 0`) the chain is
non-explosive: almost surely its jump times tend to infinity.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 2. -/
public theorem ae_tendsto_jumpTime_of_stationary [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {q : σ → σ → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    (hbdd : ∀ x, BddAbove (Set.range fun y => q y x)) {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : HasSum π 1)
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (h13 : Summable fun x => π x * totalRate q x) (P : σ → PMF σ)
    (hP : ∀ x y, (P x y).toReal = jumpProb q x y) (x₀ : σ) (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂(JumpHold.inputMeasure P),
      Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop
     := by
  have _ := hbdd x₀
  have hr := holdRate_pos hq
  have hsr := summable_weight_holdRate hq hπ hπ1 h13
  let w : σ → ℝ≥0∞ := fun x => ENNReal.ofReal (π x)
  have hw : ∑' x, w x = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hπ hπ1.summable, hπ1.tsum_eq, ENNReal.ofReal_one]
  have hfin : ∑' x, w x * ENNReal.ofReal (holdRate q x) ≠ ⊤ := by
    simp only [w, ← ENNReal.ofReal_mul (hπ _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hπ x) (hr x).le) hsr]
    exact ENNReal.ofReal_ne_top
  have hbal : ∀ y, ∑' x, w x * ENNReal.ofReal (holdRate q x) * P x y =
      w y * ENNReal.ofReal (holdRate q y) := by
    intro y
    have hb := balance_holdRate hq hsum hfwd y
    have hterm : ∀ x, w x * ENNReal.ofReal (holdRate q x) * P x y =
        ENNReal.ofReal (π x * holdRate q x * jumpProb q x y) := by
      intro x
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (P x) y), hP]
      simp only [w, ENNReal.ofReal_mul (hπ x), ENNReal.ofReal_mul (mul_nonneg (hπ x) (hr x).le)]
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun x => by
      rw [← hP x y]
      exact mul_nonneg (mul_nonneg (hπ x) (hr x).le) ENNReal.toReal_nonneg) hb.summable,
      hb.tsum_eq, ENNReal.ofReal_mul (hπ y)]
  exact ae_nonexplosion_of_balanced (holdRate q) hr P w (hw ▸ ENNReal.one_ne_top) hbal hfin x₀
    (by simpa [w, ENNReal.ofReal_eq_zero, not_le] using lt_of_le_of_ne (hπ x₀) (Ne.symm hx₀))


end WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted
