/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.NoisyEvaluations
import CSLibExt.MachineLearning.GeneralizationBounds.PACBayes

/-!
# Concentration of the rewards of selected rounds in the interaction

Let `ℙ` be the interaction over `n` rounds of a strategy and noisy evaluations `ν` with
mean-payoff function `f`, and let each round `s + 1` be selected or not according to the history
`H_s` of the rounds before it: round `s + 1` is selected when `H_s ∈ S_s`, for measurable sets
`S_s` of histories of length `s`. Write `c_s = 1_{S_s}(H_s)` and `D_s = Y_{s+1} - f(X_{s+1})`.
Then, for every real `λ`,

  `𝔼[exp(∑_{s < n} c_s (λ D_s - λ² / 8))] ≤ 1`,

and, if at most `u > 0` rounds are selected in every history, for every `a ≥ 0`,

  `ℙ(∑_{s < n} c_s D_s ≥ a) ≤ exp(-2 a² / u)` and `ℙ(∑_{s < n} c_s D_s ≤ -a) ≤ exp(-2 a² / u)`.

This is the Hoeffding–Azuma inequality for the rewards of the selected rounds, which the analysis
of hierarchical optimistic optimization (HOO) applies to the rounds that play a descendant of a
node, a selection decided by the past (Bubeck, Munos, Stoltz and Szepesvári, proofs of Lemmas 15
and 16, which use optional skipping and the Hoeffding–Azuma inequality for martingale
differences).

## Main statements

* `lintegral_exp_selectedSum_le_one`: the exponential bound.
* `interaction_le_selectedSum_le`, `interaction_selectedSum_le_neg_le`: the two tail bounds.

## Proof outline

The interaction over `n + 1` rounds is the image of
`(ℙ_n ⊗ₘ π_{n+1}) ⊗ₘ ν` under appending the new point and reward, and the selection `c_n` of
round `n + 1` is a function of the first `n` rounds. Integrating first the reward `y` of round
`n + 1`, drawn from `ν_x`, Hoeffding's lemma in centred exponential form gives
`∫ exp(λ (y - f(x)) - λ² / 8) dν_x(y) ≤ 1`, so the bound for `n + 1` rounds follows from that for
`n` rounds, by induction on `n`. The tail bounds follow from Markov's inequality applied to the
exponential with `λ = ± 4a / u`.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Appendix A.1, proofs of Lemmas 15 and 16.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval

open scoped ENNReal

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} [MeasurableSpace X] (ν : NoisyEvaluations X)

/- The sum, over the selected rounds `s + 1 ≤ n` (those with `H_s ∈ S s`), of the centred rewards
`Y_{s+1} - f(X_{s+1})`. -/
noncomputable def selectedSum (S : ∀ s : ℕ, Set (History X s)) {n : ℕ} (η : History X n) : ℝ :=
  ∑ s : Fin n, (S s).indicator (fun _ ↦ (1 : ℝ)) (Fin.take s s.isLt.le η) *
    (((η s).2 : ℝ) - meanPayoff ν (η s).1)

/- The number of selected rounds `s + 1 ≤ n`. -/
noncomputable def selectedCount (S : ∀ s : ℕ, Set (History X s)) {n : ℕ} (η : History X n) :
    ℝ :=
  ∑ s : Fin n, (S s).indicator (fun _ ↦ (1 : ℝ)) (Fin.take s s.isLt.le η)

variable {ν}

section Measurability

variable {S : ∀ s : ℕ, Set (History X s)} (hS : ∀ s, MeasurableSet (S s))
include hS

theorem measurable_selectedSum (n : ℕ) :
    Measurable fun η : History X n ↦ selectedSum ν S η :=
  Finset.measurable_sum _ fun s _ ↦
    ((measurable_const.indicator (hS s)).comp (History.measurable_take _ _)).mul
      ((measurable_subtype_coe.comp (measurable_pi_apply s).snd).sub
        ((measurable_meanPayoff ν).comp (measurable_pi_apply s).fst))

theorem measurable_selectedCount (n : ℕ) :
    Measurable fun η : History X n ↦ selectedCount S η :=
  Finset.measurable_sum _ fun s _ ↦
    (measurable_const.indicator (hS s)).comp (History.measurable_take _ _)

end Measurability

section Snoc

variable (S : ∀ s : ℕ, Set (History X s))

omit [MeasurableSpace X] in
/- Restricting a history to its first `m ≤ n` rounds forgets a round appended after them. -/
private theorem take_snoc_history {n m : ℕ} (hm : m ≤ n) (η : History X n) (p : X × I)
    (hm' : m ≤ n + 1) :
    Fin.take m hm' (Fin.snoc η p : History X (n + 1)) = Fin.take m hm η := by
  rw [← Fin.take_init m hm, Fin.init_snoc]

theorem selectedSum_snoc {n : ℕ} (η : History X n) (x : X) (y : I) :
    selectedSum ν S (Fin.snoc η (x, y) : History X (n + 1)) =
      selectedSum ν S η + (S n).indicator (fun _ ↦ (1 : ℝ)) η * ((y : ℝ) - meanPayoff ν x) := by
  unfold selectedSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    rw [take_snoc_history s.isLt.le]
  · simp only [Fin.snoc_last, Fin.val_last]
    rw [show Fin.take n (Fin.last n).isLt.le (Fin.snoc η (x, y) : History X (n + 1)) = η by
      rw [take_snoc_history le_rfl η (x, y), Fin.take_eq_self]]

omit [MeasurableSpace X] in
theorem selectedCount_snoc {n : ℕ} (η : History X n) (p : X × I) :
    selectedCount S (Fin.snoc η p : History X (n + 1)) =
      selectedCount S η + (S n).indicator (fun _ ↦ (1 : ℝ)) η := by
  unfold selectedCount
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.val_castSucc]
    rw [take_snoc_history s.isLt.le]
  · simp only [Fin.val_last]
    rw [take_snoc_history le_rfl η p, Fin.take_eq_self]

end Snoc

/- Hoeffding's lemma for a reward: `∫ exp(λ (y - f(x)) - λ² / 8) dν_x(y) ≤ 1`. -/
theorem lintegral_exp_reward_le_one (x : X) (l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (l * ((y : ℝ) - meanPayoff ν x) - l ^ 2 / 8)) ∂ν x ≤ 1 := by
  have hmeas : Measurable fun y : I ↦ Real.exp (l * ((y : ℝ) - meanPayoff ν x) - l ^ 2 / 8) :=
    Real.measurable_exp.comp
      (((measurable_subtype_coe.sub measurable_const).const_mul l).sub measurable_const)
  have hbdd : ∀ y : I, ‖Real.exp (l * ((y : ℝ) - meanPayoff ν x) - l ^ 2 / 8)‖ ≤
      Real.exp (|l|) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have h1 : |(y : ℝ) - meanPayoff ν x| ≤ 1 := by
      have := meanPayoff_mem_Icc ν x
      rw [abs_le]
      constructor <;> linarith [y.2.1, y.2.2, this.1, this.2]
    have h2 : l * ((y : ℝ) - meanPayoff ν x) ≤ |l| := by
      calc l * ((y : ℝ) - meanPayoff ν x) ≤ |l * ((y : ℝ) - meanPayoff ν x)| := le_abs_self _
        _ = |l| * |(y : ℝ) - meanPayoff ν x| := abs_mul _ _
        _ ≤ |l| * 1 := by gcongr
        _ = |l| := mul_one _
    nlinarith [sq_nonneg l]
  have hint : Integrable (fun y : I ↦ Real.exp (l * ((y : ℝ) - meanPayoff ν x) - l ^ 2 / 8))
      (ν x) :=
    (integrable_const (Real.exp |l|)).mono' hmeas.aestronglyMeasurable (ae_of_all _ hbdd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hH := MathlibExt.Probability.PACBayes.integral_exp_mul_sub_le (ν x)
    (g := fun y : I ↦ (y : ℝ)) measurable_subtype_coe (C := 1) (fun y ↦ ⟨y.2.1, y.2.2⟩) (-l)
  have hmean : ∫ z', ((z' : I) : ℝ) ∂ν x = meanPayoff ν x := rfl
  rw [hmean] at hH
  have e : (fun y : I ↦ Real.exp (l * ((y : ℝ) - meanPayoff ν x) - l ^ 2 / 8)) =
      fun y : I ↦ Real.exp (-l * (meanPayoff ν x - (y : ℝ))) * Real.exp (-(l ^ 2 / 8)) := by
    funext y
    rw [← Real.exp_add]
    ring_nf
  rw [e, integral_mul_const]
  calc (∫ y : I, Real.exp (-l * (meanPayoff ν x - (y : ℝ))) ∂ν x) * Real.exp (-(l ^ 2 / 8))
      ≤ Real.exp (1 ^ 2 * (-l) ^ 2 / 8) * Real.exp (-(l ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

variable (π : Strategy X)

/- The exponential bound: `𝔼[exp(∑_{s < n} c_s (λ D_s - λ² / 8))] ≤ 1` for every real `λ`, where
`c_s = 1_{S_s}(H_s)` selects round `s + 1` from the history before it, for measurable sets `S_s`,
and `D_s = Y_{s+1} - f(X_{s+1})`. -/
theorem lintegral_exp_selectedSum_le_one {S : ∀ s : ℕ, Set (History X s)}
    (hS : ∀ s, MeasurableSet (S s)) (l : ℝ) (n : ℕ) :
    ∫⁻ η, ENNReal.ofReal (Real.exp (l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η))
      ∂interaction ν π n ≤ 1 := by
  induction n with
  | zero =>
    simp [selectedSum, selectedCount]
  | succ n ih =>
    set F : History X n → ℝ≥0∞ := fun η ↦
      ENNReal.ofReal (Real.exp (l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η))
    have hF : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_selectedSum hS n).const_mul l).sub
          ((measurable_selectedCount hS n).const_mul _)))
    have hG : Measurable fun η : History X (n + 1) ↦
        ENNReal.ofReal (Real.exp (l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_selectedSum hS (n + 1)).const_mul l).sub
          ((measurable_selectedCount hS (n + 1)).const_mul _)))
    have hG' : Measurable fun p : (History X n × X) × I ↦ ENNReal.ofReal (Real.exp
        (l * selectedSum ν S (Fin.snoc p.1.1 (p.1.2, p.2) : History X (n + 1)) -
          l ^ 2 / 8 * selectedCount S (Fin.snoc p.1.1 (p.1.2, p.2) : History X (n + 1)))) :=
      hG.comp (History.measurable_snoc n)
    rw [interaction_succ, lintegral_map hG (History.measurable_snoc n),
      Measure.lintegral_compProd hG']
    -- Integrating the reward of round `n + 1` first.
    have key : ∀ q : History X n × X,
        ∫⁻ y, ENNReal.ofReal (Real.exp (l * selectedSum ν S
            (Fin.snoc q.1 (q.2, y) : History X (n + 1)) - l ^ 2 / 8 *
            selectedCount S (Fin.snoc q.1 (q.2, y) : History X (n + 1))))
          ∂(Kernel.prodMkLeft (History X n) ν.kernel q) ≤ F q.1 := by
      intro q
      simp only [Kernel.prodMkLeft_apply]
      have e : ∀ y : I, ENNReal.ofReal (Real.exp (l * selectedSum ν S
          (Fin.snoc q.1 (q.2, y) : History X (n + 1)) - l ^ 2 / 8 *
          selectedCount S (Fin.snoc q.1 (q.2, y) : History X (n + 1)))) =
          F q.1 * ENNReal.ofReal (Real.exp ((S n).indicator (fun _ ↦ (1 : ℝ)) q.1 *
            (l * ((y : ℝ) - meanPayoff ν q.2) - l ^ 2 / 8))) := fun y ↦ by
        rw [selectedSum_snoc, selectedCount_snoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        congr 2
        ring
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      by_cases hq : q.1 ∈ S n
      · simp only [Set.indicator_of_mem hq, one_mul]
        calc F q.1 * ∫⁻ y, ENNReal.ofReal (Real.exp (l * ((y : ℝ) - meanPayoff ν q.2) -
              l ^ 2 / 8)) ∂ν.kernel q.2
            ≤ F q.1 * 1 := by gcongr; exact lintegral_exp_reward_le_one q.2 l
          _ = F q.1 := mul_one _
      · simp only [Set.indicator_of_notMem hq, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
          lintegral_const, measure_univ, mul_one]
        exact le_rfl
    calc ∫⁻ q, ∫⁻ y, ENNReal.ofReal (Real.exp (l * selectedSum ν S
            (Fin.snoc q.1 (q.2, y) : History X (n + 1)) - l ^ 2 / 8 *
            selectedCount S (Fin.snoc q.1 (q.2, y) : History X (n + 1))))
          ∂(Kernel.prodMkLeft (History X n) ν.kernel q) ∂(interaction ν π n ⊗ₘ π.kernel n)
        ≤ ∫⁻ q, F q.1 ∂(interaction ν π n ⊗ₘ π.kernel n) := lintegral_mono key
      _ = ∫⁻ η, F η ∂interaction ν π n := by
        rw [Measure.lintegral_compProd (f := fun q ↦ F q.1) (hF.comp measurable_fst)]
        simp
      _ ≤ 1 := ih

/- The exponential bound and Markov's inequality: for measurable sets `S_s` and every real `λ` and
`b`, the histories with `b ≤ λ ∑_s c_s D_s - λ² / 8 ∑_s c_s` have probability at most `exp(-b)`. -/
theorem interaction_le_exp_selectedSum_le {S : ∀ s : ℕ, Set (History X s)}
    (hS : ∀ s, MeasurableSet (S s)) (l b : ℝ) (n : ℕ) :
    interaction ν π n {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
  set F : History X n → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (Real.exp (l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η))
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_selectedSum hS n).const_mul l).sub
        ((measurable_selectedCount hS n).const_mul _)))
  have hsub : {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η} ⊆
      {η | ENNReal.ofReal (Real.exp b) ≤ F η} := fun η hη ↦
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hη)
  have hM := mul_meas_ge_le_lintegral₀ hF.aemeasurable (μ := interaction ν π n)
    (ENNReal.ofReal (Real.exp b))
  have h1 : ENNReal.ofReal (Real.exp b) *
      interaction ν π n {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η} ≤ 1 :=
    calc ENNReal.ofReal (Real.exp b) *
          interaction ν π n {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η}
        ≤ ENNReal.ofReal (Real.exp b) *
          interaction ν π n {η | ENNReal.ofReal (Real.exp b) ≤ F η} := by
          gcongr
      _ ≤ ∫⁻ η, F η ∂interaction ν π n := hM
      _ ≤ 1 := lintegral_exp_selectedSum_le_one π hS l n
  have h2 : ENNReal.ofReal (Real.exp (-b)) * ENNReal.ofReal (Real.exp b) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc interaction ν π n {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η}
      = ENNReal.ofReal (Real.exp (-b)) * (ENNReal.ofReal (Real.exp b) *
          interaction ν π n {η | b ≤ l * selectedSum ν S η - l ^ 2 / 8 * selectedCount S η}) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-b)) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.exp (-b)) := mul_one _

/- The upper tail: for measurable sets `S_s`, if at most `u > 0` rounds are selected in every
history, then
`ℙ(∑_s c_s D_s ≥ a) ≤ exp(-2 a² / u)` for every `a ≥ 0`. -/
theorem interaction_le_selectedSum_le {S : ∀ s : ℕ, Set (History X s)}
    (hS : ∀ s, MeasurableSet (S s)) {n : ℕ} {u : ℝ} (hu : 0 < u)
    (hcount : ∀ η : History X n, selectedCount S η ≤ u) {a : ℝ} (ha : 0 ≤ a) :
    interaction ν π n {η | a ≤ selectedSum ν S η} ≤
      ENNReal.ofReal (Real.exp (-(2 * a ^ 2 / u))) := by
  refine (measure_mono fun η hη ↦ ?_).trans
    (interaction_le_exp_selectedSum_le π hS (4 * a / u) (2 * a ^ 2 / u) n)
  simp only [Set.mem_ofPred_eq] at hη ⊢
  have h1 : 4 * a / u * a ≤ 4 * a / u * selectedSum ν S η :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  have h2 : (4 * a / u) ^ 2 / 8 * selectedCount S η ≤ (4 * a / u) ^ 2 / 8 * u :=
    mul_le_mul_of_nonneg_left (hcount η) (by positivity)
  have e1 : 4 * a / u * a = 4 * a ^ 2 / u := by ring
  have e2 : (4 * a / u) ^ 2 / 8 * u = 2 * a ^ 2 / u := by field_simp; ring
  have e3 : 2 * a ^ 2 / u = 4 * a ^ 2 / u - 2 * a ^ 2 / u := by ring
  linarith

/- The lower tail: for measurable sets `S_s`, if at most `u > 0` rounds are selected in every
history, then
`ℙ(∑_s c_s D_s ≤ -a) ≤ exp(-2 a² / u)` for every `a ≥ 0`. -/
theorem interaction_selectedSum_le_neg_le {S : ∀ s : ℕ, Set (History X s)}
    (hS : ∀ s, MeasurableSet (S s)) {n : ℕ} {u : ℝ} (hu : 0 < u)
    (hcount : ∀ η : History X n, selectedCount S η ≤ u) {a : ℝ} (ha : 0 ≤ a) :
    interaction ν π n {η | selectedSum ν S η ≤ -a} ≤
      ENNReal.ofReal (Real.exp (-(2 * a ^ 2 / u))) := by
  refine (measure_mono fun η hη ↦ ?_).trans
    (interaction_le_exp_selectedSum_le π hS (-(4 * a / u)) (2 * a ^ 2 / u) n)
  simp only [Set.mem_ofPred_eq] at hη ⊢
  have h1 : 4 * a / u * a ≤ -(4 * a / u) * selectedSum ν S η := by
    have := mul_le_mul_of_nonneg_left (neg_le_neg hη) (show 0 ≤ 4 * a / u by positivity)
    rw [neg_neg] at this
    linarith
  have h2 : (-(4 * a / u)) ^ 2 / 8 * selectedCount S η ≤ (-(4 * a / u)) ^ 2 / 8 * u :=
    mul_le_mul_of_nonneg_left (hcount η) (by positivity)
  have e1 : 4 * a / u * a = 4 * a ^ 2 / u := by ring
  have e2 : (-(4 * a / u)) ^ 2 / 8 * u = 2 * a ^ 2 / u := by field_simp; ring
  have e3 : 2 * a ^ 2 / u = 4 * a ^ 2 / u - 2 * a ^ 2 / u := by ring
  linarith

end Cslib.MachineLearning.OptimisticOptimization
