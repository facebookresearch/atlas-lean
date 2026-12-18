/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Gumbel limit of the extinction time of the subcritical SIS logistic epidemic

The stochastic SIS logistic epidemic in a population of size `N` is the continuous-time Markov
chain on `{0, …, N}` (the number of infectives) with jumps `x → x + 1` at rate
`λ x (1 - x / N)` and `x → x - 1` at rate `μ x`. It is the chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path` built from the rate matrix
`sisRateMatrix`, and its extinction time `extinctionTime` is the hitting time
(`ProbabilityTheory.ctmcHittingTime`) of the absorbing state `0`.

## Main definitions

* `sisRateMatrix N λ μ`: the rate matrix of the chain.
* `extinctionTime N λ μ x₀`: the hitting time of `0` from `x₀`.
* `centring N λ μ x₀`: the centring
  `log N + 2 log (μ - λ) - log (1 + (μ - λ) N / (λ x₀)) - log μ - log λ`.

## Main results

* `tendsto_extinctionTime_gumbel`: Brightwell, House and Luczak (2018, Theorem 1.1 and
  Eq. (1.4)). If `λ(N)` and `μ(N)` are bounded away from `0` and `∞`, `(μ - λ) √N → ∞` and
  `x₀(N) (μ - λ) → ∞`, then `(μ - λ) T_N - centring` converges in distribution to the standard
  Gumbel law: its distribution function at `w` tends to `exp (-exp (-w))`.

## Proof outline

Since `0` is absorbing, `P(T_N ≤ t)` is the entry `exp (t Q) x₀ 0` of the transition function,
up to the boundary of the event. The proof squeezes this entry between two barriers, using a
comparison principle: since `exp (t Q)` is entrywise nonnegative, a function `V` of time and
state with `V' ≤ Q V` satisfies `V T ≤ exp (T Q) V 0`, and the reverse holds for `V' ≥ Q V`.

* Upper barrier. Let `κ = λ / ((μ - λ) N)` and `g y = y / (1 + κ y)`. Then
  `-(μ - λ + 2 μ κ) g ≤ Q g ≤ -(μ - λ) g`, and `z(t) ^ g(y)` is a supersolution, where `z` is the
  extinction probability of the linear birth–death chain with birth rate `λ - 2 μ κ` and death
  rate `μ`.
* Lower barrier. The extinction probability `p(t) ^ y` of the linear chain with rates `λ` and `μ`
  is a subsolution. At time `s`, the chain is run down so that `E g(X_s) ≤ e^{-(μ - λ) s} g(x₀)`
  is of order `min (g x₀, √N)`. From there, Jensen's inequality, in tangent-line form for the
  convex function `u ↦ exp (-r u / (1 - κ u))`, gives the lower bound.

At the centred time, both bounds tend to `exp (-exp (-w))`. The condition `(μ - λ) √N → ∞`
makes the corrections of order `κ` negligible.

## References

* G. Brightwell, T. House and M. Luczak, "Extinction times in the subcritical stochastic SIS
  logistic epidemic", J. Math. Biol. (2018), Theorem 1.1 and Eq. (1.4) (arXiv:1312.7449).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The rate matrix of the SIS logistic chain on the states `0, …, N`: from `x` the chain jumps
to `x + 1` at rate `λ x (1 - x / N)` and to `x - 1` at rate `μ x`; the diagonal entry is minus
the total rate. It is a rate matrix (`IsRateMatrix`) whenever `λ, μ ≥ 0`. -/
noncomputable def sisRateMatrix (N : ℕ) (lam mu : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then lam * (i : ℝ) * (1 - (i : ℝ) / N)
    else if (j : ℕ) + 1 = (i : ℕ) then mu * (i : ℝ)
    else if j = i then -(lam * (i : ℝ) * (1 - (i : ℝ) / N) + mu * (i : ℝ))
    else 0

/-- The extinction time `T_N`: the hitting time of the absorbing state `0` by the SIS logistic
chain started at `x₀`, for the step sequence `ω` (valued in `ℝ≥0∞`). -/
noncomputable def extinctionTime (N : ℕ) (lam mu : ℝ) (x₀ : Fin (N + 1))
    (ω : ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ) : ENNReal :=
  ctmcHittingTime (sisRateMatrix N lam mu) x₀ {0} ω

/-- The centring of Brightwell, House and Luczak (2018, Eq. (1.4)):
`log N + 2 log (μ - λ) - log (1 + (μ - λ) N / (λ x₀)) - log μ - log λ`. -/
noncomputable def centring (N : ℕ) (lam mu : ℝ) (x₀ : ℕ) : ℝ :=
  Real.log N + 2 * Real.log (mu - lam) - Real.log (1 + (mu - lam) * N / (lam * x₀))
    - Real.log mu - Real.log lam

open Finset Matrix Set
open scoped NNReal ENNReal

/-! ### The generator of the chain -/

/-- The generator acting on a function of the state. -/
private lemma sisRateMatrix_mulVec (N : ℕ) (lam mu : ℝ) (F : ℕ → ℝ) (i : Fin (N + 1)) :
    (sisRateMatrix N lam mu *ᵥ fun j => F j) i =
      lam * (i : ℝ) * (1 - (i : ℝ) / N) * (F ((i : ℕ) + 1) - F i) +
        mu * (i : ℝ) * (F ((i : ℕ) - 1) - F i) := by
  set b := lam * (i : ℝ) * (1 - (i : ℝ) / N)
  set d := mu * (i : ℝ)
  have key : ∀ j : Fin (N + 1), sisRateMatrix N lam mu i j * F j =
      (if (j : ℕ) = (i : ℕ) + 1 then b * F j else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then d * F j else 0) +
      (if (j : ℕ) = (i : ℕ) then -(b + d) * F j else 0) := by
    intro j
    simp only [sisRateMatrix, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp only [mulVec, dotProduct, key, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) + 1 then b * F j else 0),
    Fin.sum_univ_eq_sum_range (fun j => if j + 1 = (i : ℕ) then d * F j else 0),
    Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) then -(b + d) * F j else 0),
    sum_ite_eq', sum_ite_eq']
  have hi := i.isLt
  have h1 : (if (i : ℕ) + 1 ∈ range (N + 1) then b * F ((i : ℕ) + 1) else 0) =
      b * F ((i : ℕ) + 1) := by
    split_ifs with h
    · rfl
    · have hiN : (i : ℕ) = N := by simp only [Finset.mem_range] at h; omega
      have hb : b = 0 := by
        simp only [b, hiN]
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · simp [h0]
        · rw [div_self (by exact_mod_cast h0.ne')]; ring
      rw [hb, zero_mul]
  have h2 : (∑ j ∈ range (N + 1), if j + 1 = (i : ℕ) then d * F j else 0) =
      d * F ((i : ℕ) - 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have hd : d = 0 := by simp [d, h0]
      simp [h0, hd]
    · rw [sum_eq_single ((i : ℕ) - 1)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro h
        simp only [Finset.mem_range] at h
        omega
  rw [h1, h2, ite_eq_left (by simp only [Finset.mem_range]; omega)]
  ring

/-- The absorbing state `0` has exit rate zero. -/
private lemma sisRateMatrix_zero_zero (N : ℕ) (lam mu : ℝ) : sisRateMatrix N lam mu 0 0 = 0 := by
  simp [sisRateMatrix]

/-! ### A comparison principle for the transition function -/

/-- If `V' ≤ Q V` on `[0, T]`, then `V T ≤ P T V 0`. -/
private lemma le_ctmcTransition_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {T : ℝ} (hT : 0 ≤ T) {V V' : ℝ → ι → ℝ}
    (hV : ∀ s ∈ Icc 0 T, ∀ j, HasDerivAt (fun u => V u j) (V' s j) s)
    (hsub : ∀ s ∈ Icc 0 T, ∀ j, V' s j ≤ (Q *ᵥ V s) j) (i : ι) :
    V T i ≤ (ctmcTransition Q T *ᵥ V 0) i := by
  set W : ℝ → ℝ := fun s => ∑ j, ctmcTransition Q (T - s) i j * V s j with hW
  have hP : ∀ s j, HasDerivAt (fun u => ctmcTransition Q (T - u) i j)
      (-(∑ k, ctmcTransition Q (T - s) i k * Q k j)) s := by
    intro s j
    have h := hasDerivAt_ctmcTransition_forward Q (T - s)
    have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j
    have h2 := h1.comp s ((hasDerivAt_id s).const_sub T)
    simpa [Matrix.mul_apply, Function.comp_def] using h2
  have hWd : ∀ s ∈ Icc 0 T, HasDerivAt W (∑ j, (-(∑ k, ctmcTransition Q (T - s) i k * Q k j) *
      V s j + ctmcTransition Q (T - s) i j * V' s j)) s := by
    intro s hs
    exact HasDerivAt.fun_sum fun j _ => (hP s j).mul (hV s hs j)
  have hWd' : ∀ s ∈ Icc 0 T, (∑ j, (-(∑ k, ctmcTransition Q (T - s) i k * Q k j) *
      V s j + ctmcTransition Q (T - s) i j * V' s j)) ≤ 0 := by
    intro s hs
    have hswap : (∑ j, (∑ k, ctmcTransition Q (T - s) i k * Q k j) * V s j) =
        ∑ k, ctmcTransition Q (T - s) i k * (Q *ᵥ V s) k := by
      simp only [mulVec, dotProduct, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      ring
    have hle : ∑ j, ctmcTransition Q (T - s) i j * V' s j ≤
        ∑ k, ctmcTransition Q (T - s) i k * (Q *ᵥ V s) k :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsub s hs j)
        (hQ.ctmcTransition_nonneg (by linarith [hs.2]) i j)
    have : (∑ j, (-(∑ k, ctmcTransition Q (T - s) i k * Q k j) * V s j +
        ctmcTransition Q (T - s) i j * V' s j)) =
        ∑ j, ctmcTransition Q (T - s) i j * V' s j -
          ∑ j, (∑ k, ctmcTransition Q (T - s) i k * Q k j) * V s j := by
      rw [sum_add_distrib]
      simp only [neg_mul, sum_neg_distrib]
      ring
    rw [this, hswap]
    linarith
  have hanti : AntitoneOn W (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun s hs => (hWd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hWd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hWd s (Ioo_subset_Icc_self hs)).deriv]
      exact hWd' s (Ioo_subset_Icc_self hs)
  have h := hanti ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
  simp only [hW, sub_self, ctmcTransition_zero, sub_zero, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq, Finset.mem_univ] at h
  simpa [mulVec, dotProduct] using h

/-- If `V' ≥ Q V` on `[0, T]`, then `P T V 0 ≤ V T`. -/
private lemma ctmcTransition_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : IsRateMatrix Q) {T : ℝ} (hT : 0 ≤ T) {V V' : ℝ → ι → ℝ}
    (hV : ∀ s ∈ Icc 0 T, ∀ j, HasDerivAt (fun u => V u j) (V' s j) s)
    (hsup : ∀ s ∈ Icc 0 T, ∀ j, (Q *ᵥ V s) j ≤ V' s j) (i : ι) :
    (ctmcTransition Q T *ᵥ V 0) i ≤ V T i := by
  have h := le_ctmcTransition_mulVec hQ hT (V := fun s => -V s) (V' := fun s => -V' s)
    (fun s hs j => (hV s hs j).neg) (fun s hs j => by
      simp only [Matrix.mulVec_neg, Pi.neg_apply, neg_le_neg_iff]
      exact hsup s hs j) i
  simpa [Matrix.mulVec_neg] using h

/-! ### Absorption and the law of the extinction time -/

/-- Once at `0`, the chain stays there. -/
private lemma ctmcPath_absorb {N : ℕ} {lam mu : ℝ} (x : Fin (N + 1))
    (ω : ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hs : ctmcPath (sisRateMatrix N lam mu) x ω s = 0) :
    ctmcPath (sisRateMatrix N lam mu) x ω t = 0 := by
  classical
  set Q := sisRateMatrix N lam mu
  by_cases h : ∃ n, (s : ℝ≥0∞) < ctmcJumpTime Q x ω (n + 1)
  · set n := Nat.find h with hn
    have hspec : (s : ℝ≥0∞) < ctmcJumpTime Q x ω (n + 1) := Nat.find_spec h
    have hTn : ctmcJumpTime Q x ω n ≤ s := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]; simp [ctmcJumpTime]
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := Nat.find_min h (show m < Nat.find h by omega)
        rw [hm]
        exact not_lt.1 this
    have hsn := ctmcPath_eq_of_mem (Q := Q) x ω hTn hspec
    have hY : ctmcJumpChain x ω n = 0 := hsn ▸ hs
    have hinf : ctmcJumpTime Q x ω (n + 1) = ∞ := by
      rw [ctmcJumpTime, sum_range_succ]
      simp [ctmcHoldingTime, hY, Q, sisRateMatrix_zero_zero]
    rw [ctmcPath_eq_of_mem (Q := Q) x ω (le_trans hTn (by exact_mod_cast hst))
      (by rw [hinf]; exact ENNReal.coe_lt_top), hY]
  · have h' : ¬ ∃ n, (t : ℝ≥0∞) < ctmcJumpTime Q x ω (n + 1) := fun ⟨n, hn⟩ =>
      h ⟨n, lt_of_le_of_lt (by exact_mod_cast hst) hn⟩
    unfold ctmcPath at hs ⊢
    rw [dite_eq_right h] at hs
    rw [dite_eq_right h']
    exact hs

private lemma extinctionTime_le {N : ℕ} {lam mu : ℝ} {x : Fin (N + 1)}
    {ω : ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ} {t : ℝ≥0}
    (h : ctmcPath (sisRateMatrix N lam mu) x ω t = 0) : extinctionTime N lam mu x ω ≤ t :=
  iInf₂_le t (by simpa using h)

private lemma ctmcPath_eq_zero_of_lt {N : ℕ} {lam mu : ℝ} {x : Fin (N + 1)}
    {ω : ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ} {t : ℝ≥0}
    (h : extinctionTime N lam mu x ω < t) : ctmcPath (sisRateMatrix N lam mu) x ω t = 0 := by
  unfold extinctionTime ctmcHittingTime at h
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 h
  obtain ⟨hs0, hlt⟩ := iInf_lt_iff.1 hs
  exact ctmcPath_absorb x ω (le_of_lt (by exact_mod_cast hlt)) hs0

/-- Lower bound on the probability of the event by the transition function. -/
private lemma ctmcTransition_le_prob {N : ℕ} {lam mu : ℝ}
    (hQ : IsRateMatrix (sisRateMatrix N lam mu)) (x : Fin (N + 1)) {e c w : ℝ} (he : 0 < e)
    (hτ : 0 ≤ (w + c) / e) :
    ctmcTransition (sisRateMatrix N lam mu) ((w + c) / e) x 0 ≤ (ctmcInputMeasure hQ).real
      {ω | e * (extinctionTime N lam mu x ω).toReal - c ≤ w} := by
  set τ : ℝ≥0 := ⟨(w + c) / e, hτ⟩
  rw [show (w + c) / e = (τ : ℝ) from rfl, ← hQ.ctmcInputMeasure_real_ctmcPath_eq x 0 τ]
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  have h := extinctionTime_le (lam := lam) (mu := mu) hω
  have hne : extinctionTime N lam mu x ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
  have h2 : (extinctionTime N lam mu x ω).toReal ≤ (w + c) / e := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top h
    rw [ENNReal.coe_toReal] at this
    exact this
  have h3 := mul_le_mul_of_nonneg_left h2 he.le
  rw [mul_div_cancel₀ _ he.ne'] at h3
  change e * (extinctionTime N lam mu x ω).toReal - c ≤ w
  linarith

/-- Upper bound on the probability of the event by the transition function. -/
private lemma prob_le_ctmcTransition {N : ℕ} {lam mu : ℝ}
    (hQ : IsRateMatrix (sisRateMatrix N lam mu)) (x : Fin (N + 1)) {e c w : ℝ} (he : 0 < e)
    (hτ : 0 ≤ (w + c) / e) {δ t' : ℝ} (hδ : 0 < δ) (ht' : 0 ≤ t') :
    (ctmcInputMeasure hQ).real {ω | e * (extinctionTime N lam mu x ω).toReal - c ≤ w} ≤
      ctmcTransition (sisRateMatrix N lam mu) ((w + c) / e + δ) x 0 +
        (1 - ctmcTransition (sisRateMatrix N lam mu) t' x 0) := by
  set Q := sisRateMatrix N lam mu
  set τ : ℝ≥0 := ⟨(w + c) / e + δ, by linarith⟩
  set σ : ℝ≥0 := ⟨t', ht'⟩
  have hA : {ω | e * (extinctionTime N lam mu x ω).toReal - c ≤ w} ⊆
      {ω | ctmcPath Q x ω τ = 0} ∪ {ω | ctmcPath Q x ω σ = 0}ᶜ := by
    intro ω hω
    replace hω : e * (extinctionTime N lam mu x ω).toReal - c ≤ w := hω
    by_cases hT : extinctionTime N lam mu x ω = ∞
    · right
      intro h0
      have := extinctionTime_le (lam := lam) (mu := mu) (show ctmcPath Q x ω σ = 0 from h0)
      rw [hT] at this
      exact absurd this (not_le.2 ENNReal.coe_lt_top)
    · left
      change ctmcPath Q x ω τ = 0
      refine ctmcPath_eq_zero_of_lt ?_
      have h1 : (extinctionTime N lam mu x ω).toReal ≤ (w + c) / e := by
        rw [le_div_iff₀ he]; linarith
      have h2 : (extinctionTime N lam mu x ω).toReal < (τ : ℝ) := by
        change _ < (w + c) / e + δ; linarith
      rw [← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg h2)).2 h2
  have hmeas : MeasurableSet {ω | ctmcPath Q x ω σ = 0} :=
    measurable_ctmcPath x σ (measurableSet_singleton 0)
  calc _ ≤ (ctmcInputMeasure hQ).real
        ({ω | ctmcPath Q x ω τ = 0} ∪ {ω | ctmcPath Q x ω σ = 0}ᶜ) :=
        measureReal_mono hA (measure_ne_top _ _)
    _ ≤ (ctmcInputMeasure hQ).real {ω | ctmcPath Q x ω τ = 0} +
        (ctmcInputMeasure hQ).real {ω | ctmcPath Q x ω σ = 0}ᶜ := measureReal_union_le _ _
    _ = _ := by
        rw [measureReal_compl hmeas, probReal_univ,
          hQ.ctmcInputMeasure_real_ctmcPath_eq x 0 τ, hQ.ctmcInputMeasure_real_ctmcPath_eq x 0 σ]
        rfl

/-! ### The linear birth–death chain -/

/-- The extinction probability by time `t` of the linear birth–death chain with birth rate `a`
and death rate `m`, started from one individual. -/
private noncomputable def lbd (a m t : ℝ) : ℝ :=
  m * (1 - Real.exp (-(m - a) * t)) / (m - a * Real.exp (-(m - a) * t))

private lemma lbd_den_pos {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 ≤ t) :
    0 < m - a * Real.exp (-(m - a) * t) := by
  have hE : Real.exp (-(m - a) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hE0 := Real.exp_pos (-(m - a) * t)
  have h : m - a * Real.exp (-(m - a) * t) =
      m * (1 - Real.exp (-(m - a) * t)) + (m - a) * Real.exp (-(m - a) * t) := by ring
  rw [h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le (by linarith)) (mul_pos he hE0)

private lemma one_sub_lbd {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 ≤ t) :
    1 - lbd a m t = (m - a) * Real.exp (-(m - a) * t) / (m - a * Real.exp (-(m - a) * t)) := by
  have hd := (lbd_den_pos hm he ht).ne'
  rw [lbd, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

private lemma lbd_zero (a m : ℝ) : lbd a m 0 = 0 := by
  simp [lbd]

private lemma lbd_nonneg {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 ≤ t) :
    0 ≤ lbd a m t := by
  have hE : Real.exp (-(m - a) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact div_nonneg (mul_nonneg hm.le (by linarith)) (lbd_den_pos hm he ht).le

private lemma lbd_pos {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 < t) :
    0 < lbd a m t := by
  have hE : Real.exp (-(m - a) * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  exact div_pos (mul_pos hm (by linarith)) (lbd_den_pos hm he ht.le)

private lemma lbd_lt_one {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 ≤ t) :
    lbd a m t < 1 := by
  have h := one_sub_lbd hm he ht
  have : 0 < (m - a) * Real.exp (-(m - a) * t) / (m - a * Real.exp (-(m - a) * t)) :=
    div_pos (mul_pos he (Real.exp_pos _)) (lbd_den_pos hm he ht)
  linarith

/-- The extinction probability solves `z' = (1 - z) (m - a z)`. -/
private lemma hasDerivAt_lbd {a m t : ℝ} (hm : 0 < m) (he : 0 < m - a) (ht : 0 ≤ t) :
    HasDerivAt (lbd a m) ((1 - lbd a m t) * (m - a * lbd a m t)) t := by
  have hd := (lbd_den_pos hm he ht).ne'
  have hE := ((hasDerivAt_id t).const_mul (-(m - a))).exp
  simp only [id, mul_one] at hE
  have h := ((hE.const_sub 1).const_mul m).div ((hE.const_mul a).const_sub m) hd
  change HasDerivAt (fun s => m * (1 - Real.exp (-(m - a) * s)) /
    (m - a * Real.exp (-(m - a) * s))) _ t
  convert h using 1
  simp only [lbd]
  generalize Real.exp (-(m - a) * t) = E at hd ⊢
  rw [eq_div_iff (pow_ne_zero 2 hd)]
  generalize hq : m * (1 - E) / (m - a * E) = q
  have hq' : q * (m - a * E) = m * (1 - E) := by rw [← hq]; exact div_mul_cancel₀ _ hd
  linear_combination (-(a + m) * (m - a * E) + a * (q * (m - a * E) + m * (1 - E))) * hq'

/-! ### The concave test function -/

/-- The test function `y ↦ y / (1 + κ y)`. -/
private noncomputable def gF (κ y : ℝ) : ℝ := y / (1 + κ * y)

private lemma gF_nonneg {κ y : ℝ} (hκ : 0 ≤ κ) (hy : 0 ≤ y) : 0 ≤ gF κ y :=
  div_nonneg hy (by positivity)

/-- The test function nearly solves `Q g = -(μ - λ) g`. -/
private lemma gF_ineq {lam e κ N y : ℝ} (hκ : 0 < κ) (he : 0 < e) (hκN : κ * (e * N) = lam)
    (hy1 : 1 ≤ y) (hyN : y ≤ N) :
    0 ≤ gF κ (y + 1) - gF κ y ∧ gF κ (y + 1) - gF κ y ≤ 1 ∧
    0 ≤ gF κ y - gF κ (y - 1) ∧ gF κ y - gF κ (y - 1) ≤ 1 ∧
    (lam + e) * y * (gF κ y - gF κ (y - 1)) ≤ (lam + e) * gF κ y ∧
    lam * y * (1 - y / N) * (gF κ (y + 1) - gF κ y) -
      (lam + e) * y * (gF κ y - gF κ (y - 1)) ≤ -e * gF κ y ∧
    -(e + 2 * (lam + e) * κ) * gF κ y ≤ lam * y * (1 - y / N) * (gF κ (y + 1) - gF κ y) -
      (lam + e) * y * (gF κ y - gF κ (y - 1)) := by
  have hN : 0 < N := by linarith
  set Y := 1 + κ * y with hYdef
  have hY : 1 < Y := by nlinarith
  have hYm : 1 ≤ Y - κ := by nlinarith
  have hYp : 1 < Y + κ := by linarith
  have hp : gF κ (y + 1) - gF κ y = 1 / (Y * (Y + κ)) := by
    simp only [gF]
    rw [div_sub_div _ _ (by nlinarith) (by linarith), div_eq_div_iff (by nlinarith) (by nlinarith)]
    ring
  have hm : gF κ y - gF κ (y - 1) = 1 / (Y * (Y - κ)) := by
    simp only [gF]
    rw [div_sub_div _ _ (by linarith) (by nlinarith), div_eq_div_iff (by nlinarith) (by nlinarith)]
    ring
  have hg : gF κ y = y / Y := rfl
  have hb : lam * y * (1 - y / N) = κ * e * y * (N - y) := by
    rw [← hκN]; field_simp
  have hYY : 1 ≤ Y * (Y - κ) := by nlinarith
  have hYY' : 1 ≤ Y * (Y + κ) := by nlinarith
  have hD : 1 ≤ (Y + κ) * (Y - κ) := by nlinarith
  have key : κ * e * y * (N - y) * (1 / (Y * (Y + κ))) - (lam + e) * y * (1 / (Y * (Y - κ)))
      + e * (y / Y) = y / Y * κ * (e * (Y - κ) - 2 * (lam + e)) / ((Y + κ) * (Y - κ)) := by
    have h0 : Y ≠ 0 := by linarith
    have h1 : Y - κ ≠ 0 := by linarith
    have h2 : Y + κ ≠ 0 := by linarith
    rw [← hκN]
    field_simp
    rw [hYdef]
    ring
  have hupper : e * (Y - κ) - 2 * (lam + e) ≤ 0 := by
    have : e * Y ≤ lam + e := by
      rw [hYdef, ← hκN]; nlinarith [mul_le_mul_of_nonneg_left hyN (mul_nonneg he.le hκ.le)]
    nlinarith
  have hgy : 0 ≤ y / Y := div_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; positivity
  · rw [hp, div_le_one (by linarith)]; exact hYY'
  · rw [hm]; exact div_nonneg zero_le_one (by linarith)
  · rw [hm, div_le_one (by linarith)]; exact hYY
  · rw [hm, hg]
    have h1 : y * (1 / (Y * (Y - κ))) ≤ y / Y := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ Y))
        (by linarith : (0 : ℝ) ≤ Y - κ - 1)]
    have hl : 0 ≤ lam + e := by nlinarith [mul_pos hκ (mul_pos he hN)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hl
  · rw [hp, hm, hb, hg]
    have h2 : y / Y * κ * (e * (Y - κ) - 2 * (lam + e)) / ((Y + κ) * (Y - κ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hgy hκ.le) hupper) (by linarith)
    linarith
  · rw [hp, hm, hb, hg]
    have h3 : -(2 * (lam + e) * κ) * (y / Y) ≤
        y / Y * κ * (e * (Y - κ) - 2 * (lam + e)) / ((Y + κ) * (Y - κ)) := by
      rw [le_div_iff₀ (by linarith)]
      have h4 : 0 ≤ y / Y * κ := mul_nonneg hgy hκ.le
      have h5 : 0 ≤ e * (Y - κ) := mul_nonneg he.le (by linarith)
      nlinarith [mul_nonneg h4 h5, mul_nonneg h4 (sub_nonneg.2 hD)]
    linarith

/-! ### Elementary inequalities -/

private lemma one_sub_le_exp {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    1 - L ≤ Real.exp (-(L + L ^ 2 / 2)) := by
  have habs : |-L| ≤ 1 := by rw [abs_neg, abs_of_nonneg hL0]; exact hL1
  have h3 := Real.exp_bound habs (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg hL0] at h3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h3
  have h4 := (abs_le.1 h3).1
  have h5 : 1 - L + L ^ 2 / 2 - 2 / 9 * L ^ 3 ≤ Real.exp (-L) := by nlinarith
  have h6 : 1 - L ^ 2 / 2 ≤ Real.exp (-(L ^ 2 / 2)) := by
    have := Real.add_one_le_exp (-(L ^ 2 / 2)); linarith
  have h7 : 0 ≤ 1 - L + L ^ 2 / 2 - 2 / 9 * L ^ 3 := by nlinarith [pow_nonneg hL0 2]
  have h8 : 0 ≤ 1 - L ^ 2 / 2 := by nlinarith
  have h9 := mul_le_mul h5 h6 h8 (Real.exp_pos _).le
  rw [← Real.exp_add, show -L + -(L ^ 2 / 2) = -(L + L ^ 2 / 2) by ring] at h9
  nlinarith [mul_nonneg (pow_nonneg hL0 3) (show 0 ≤ 5 / 18 - L / 4 by linarith), pow_nonneg hL0 5]

/-- The tangent line of the convex function `u ↦ exp (-r u / (1 - κ u))` at `a`, evaluated at
`u = y / (1 + κ y)`, lies below `exp (-r y)`. -/
private lemma tangent_le {κ r a y : ℝ} (hκ : 0 < κ) (hr : 3 * κ ≤ r) (ha0 : 0 ≤ a)
    (ha : κ * a < 1) (hy : 0 ≤ y) :
    Real.exp (-(r * a / (1 - κ * a))) * (1 - r * (gF κ y - a) / (1 - κ * a) ^ 2) ≤
      Real.exp (-(r * y)) := by
  set A := 1 - κ * a with hAdef
  have hA : 0 < A := by linarith
  have hA1 : A ≤ 1 := by nlinarith
  have hY : 0 < 1 + κ * y := by positivity
  set u := gF κ y with hu
  set B := 1 - κ * u with hBdef
  have hBY : B * (1 + κ * y) = 1 := by
    rw [hBdef, hu, gF]; field_simp; ring
  have hB : 0 < B := by
    by_contra h; push Not at h; nlinarith
  have hu0 : 0 ≤ u := gF_nonneg hκ.le hy
  have hB1 : B ≤ 1 := by nlinarith
  set L := r * (u - a) / A ^ 2 with hLdef
  set D := r * y - r * a / A with hDdef
  have hLA : L * A ^ 2 = r * (u - a) := by rw [hLdef]; field_simp
  have hyB : y = u / B := by
    rw [eq_div_iff hB.ne', hBdef, hu, gF]; field_simp; ring
  have hDB : D * B = L * A := by
    rw [hDdef, hyB, hLdef]; field_simp; rw [hBdef]; ring
  have hAB : A - B = κ * (u - a) := by rw [hAdef, hBdef]; ring
  have key : 1 - L ≤ Real.exp (-D) := by
    by_cases hδ : a ≤ u
    · have hL0 : 0 ≤ L := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      by_cases hL : 1 ≤ L
      · linarith [Real.exp_pos (-D)]
      push Not at hL
      have hDle : D ≤ L + L ^ 2 / 2 := by
        have h1 : κ * (2 + L) * A ≤ r := by
          have h0 := mul_le_mul (show 2 + L ≤ 3 by linarith) hA1 hA.le (by norm_num : (0 : ℝ) ≤ 3)
          calc κ * (2 + L) * A = κ * ((2 + L) * A) := by ring
            _ ≤ κ * 3 := mul_le_mul_of_nonneg_left (by linarith) hκ.le
            _ ≤ r := by linarith
        have h2 : κ * (u - a) * (2 + L) * A ≤ L * A ^ 2 := by
          rw [hLA]; nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hδ)]
        have h3 : κ * (u - a) * (2 + L) ≤ L * A := by
          by_contra h; push Not at h; nlinarith
        have h4 : D * B ≤ (L + L ^ 2 / 2) * B := by
          rw [hDB]; nlinarith
        exact le_of_mul_le_mul_right h4 hB
      calc 1 - L ≤ Real.exp (-(L + L ^ 2 / 2)) := one_sub_le_exp hL0 hL.le
        _ ≤ Real.exp (-D) := Real.exp_le_exp.2 (by linarith)
    · push Not at hδ
      have hL0 : L < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith)
        (by linarith)) (by positivity)
      have hD0 : D < 0 := by
        have : D * B < 0 := by rw [hDB]; exact mul_neg_of_neg_of_pos hL0 hA
        by_contra h; push Not at h; nlinarith
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -D by linarith)
      have h1 : 2 * κ * B ≤ r := by nlinarith
      have h2 : (D - L) * (2 * B ^ 2) ≤ D ^ 2 * B ^ 2 := by
        have e1 : (D - L) * B = L * κ * (u - a) := by
          have : D * B - L * B = L * (A - B) := by rw [hDB]; ring
          rw [sub_mul, this, hAB]; ring
        have e2 : D ^ 2 * B ^ 2 = L * r * (u - a) := by
          rw [show D ^ 2 * B ^ 2 = (D * B) ^ 2 by ring, hDB, mul_assoc, ← hLA]; ring
        have e3 : (D - L) * (2 * B ^ 2) = 2 * B * (L * κ * (u - a)) := by
          rw [← e1]; ring
        rw [e3, e2]
        have hLu : 0 < L * (u - a) := mul_pos_of_neg_of_neg hL0 (by linarith)
        nlinarith
      have h3 : D - L ≤ D ^ 2 / 2 := by
        have hB2 : 0 < 2 * B ^ 2 := by positivity
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      nlinarith
  calc Real.exp (-(r * a / A)) * (1 - L) ≤ Real.exp (-(r * a / A)) * Real.exp (-D) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = Real.exp (-(r * y)) := by rw [← Real.exp_add, hDdef]; ring_nf

/-- Jensen's inequality along the tangent line. -/
private lemma exp_le_sum {ι : Type*} [Fintype ι] (P y : ι → ℝ) (hP : ∀ j, 0 ≤ P j)
    (hsum : ∑ j, P j = 1) (hy : ∀ j, 0 ≤ y j) {κ r a : ℝ} (hκ : 0 < κ) (hr : 3 * κ ≤ r)
    (ha0 : 0 ≤ a) (ha : κ * a < 1) (hmean : ∑ j, P j * gF κ (y j) ≤ a) :
    Real.exp (-(r * a / (1 - κ * a))) ≤ ∑ j, P j * Real.exp (-(r * y j)) := by
  set E := Real.exp (-(r * a / (1 - κ * a)))
  set A := 1 - κ * a
  have hA : 0 < A := by linarith
  have h1 : ∑ j, P j * (E * (1 - r * (gF κ (y j) - a) / A ^ 2)) ≤
      ∑ j, P j * Real.exp (-(r * y j)) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tangent_le hκ hr ha0 ha (hy j)) (hP j)
  have h2 : ∑ j, P j * (E * (1 - r * (gF κ (y j) - a) / A ^ 2)) =
      E - E * r / A ^ 2 * (∑ j, P j * gF κ (y j) - a) := by
    have h3 : ∀ j, P j * (E * (1 - r * (gF κ (y j) - a) / A ^ 2)) =
        E * P j - E * r / A ^ 2 * (P j * gF κ (y j)) + E * r / A ^ 2 * a * P j := by
      intro j; field_simp; ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum]
    ring
  have h4 : 0 ≤ E * r / A ^ 2 := by
    have : 0 ≤ r := by linarith
    positivity
  nlinarith

/-! ### Barriers for the transition function -/

/-- The linear chain gives a lower barrier: `P_y(X T = 0) ≥ z(T) ^ y`. -/
private lemma lbd_pow_le (N : ℕ) {lam mu : ℝ} (hl : 0 ≤ lam) (hm : 0 < mu) (he : 0 < mu - lam)
    (hQ : IsRateMatrix (sisRateMatrix N lam mu)) {T : ℝ} (hT : 0 ≤ T) (y : Fin (N + 1)) :
    lbd lam mu T ^ (y : ℕ) ≤ ctmcTransition (sisRateMatrix N lam mu) T y 0 := by
  have h := le_ctmcTransition_mulVec hQ hT
    (V := fun s (j : Fin (N + 1)) => lbd lam mu s ^ (j : ℕ))
    (V' := fun s (j : Fin (N + 1)) => ((j : ℕ) : ℝ) * lbd lam mu s ^ ((j : ℕ) - 1) *
      ((1 - lbd lam mu s) * (mu - lam * lbd lam mu s)))
    (fun s hs j => (hasDerivAt_lbd hm he hs.1).pow (j : ℕ)) (fun s hs j => ?_) y
  · have h0 : (ctmcTransition (sisRateMatrix N lam mu) T *ᵥ
        fun j : Fin (N + 1) => lbd lam mu 0 ^ (j : ℕ)) y =
        ctmcTransition (sisRateMatrix N lam mu) T y 0 := by
      simp only [lbd_zero, mulVec, dotProduct]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [zero_pow this]
      · simp
    rw [h0] at h
    exact h
  · set p := lbd lam mu s
    have hp0 : 0 ≤ p := lbd_nonneg hm he hs.1
    have hp1 : p ≤ 1 := (lbd_lt_one hm he hs.1).le
    have hmv := sisRateMatrix_mulVec N lam mu (fun n => p ^ n) j
    rw [hmv]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [h0]
    · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      push_cast
      have key : lam * (k + 1) * (1 - (k + 1) / N) * (p ^ (k + 1 + 1) - p ^ (k + 1)) +
          mu * (k + 1) * (p ^ k - p ^ (k + 1)) - (k + 1) * p ^ k * ((1 - p) * (mu - lam * p)) =
          (k + 1) ^ 2 * p ^ (k + 1) * (1 - p) * lam / N := by ring
      have : 0 ≤ ((k : ℝ) + 1) ^ 2 * p ^ (k + 1) * (1 - p) * lam / N := by
        have : (0 : ℝ) ≤ 1 - p := by linarith
        positivity
      linarith

/-- One step of the supersolution inequality. -/
private lemma super_step {b d g Δp Δm ℓ mu lt : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hp0 : 0 ≤ Δp) (hp1 : Δp ≤ 1) (hm0 : 0 ≤ Δm) (hm1 : Δm ≤ 1) (hℓ : ℓ ≤ 0)
    (hA : d * Δm ≤ mu * g) (hB : lt * g - b * Δp ≤ mu * g - d * Δm) :
    b * (Real.exp (ℓ * Δp) - 1) + d * (Real.exp (-ℓ * Δm) - 1) ≤
      g * ((1 - Real.exp ℓ) * (mu - lt * Real.exp ℓ) / Real.exp ℓ) := by
  set z := Real.exp ℓ with hzdef
  have hz : 0 < z := Real.exp_pos ℓ
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.2 hℓ
  have c1 : Real.exp (ℓ * Δp) ≤ 1 - Δp + Δp * z := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ℓ) (sub_nonneg.2 hp1) hp0
      (sub_add_cancel 1 Δp)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [mul_comm]; exact this
  have c2 : Real.exp (-ℓ * Δm) ≤ 1 - Δm + Δm * z⁻¹ := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-ℓ)) (sub_nonneg.2 hm1) hm0
      (sub_add_cancel 1 Δm)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg] at this
    rw [mul_comm]
    exact this
  have hL : b * (Real.exp (ℓ * Δp) - 1) + d * (Real.exp (-ℓ * Δm) - 1) ≤
      (1 - z) * (d * Δm - b * Δp * z) / z := by
    have e : (1 - z) * (d * Δm - b * Δp * z) / z = b * (Δp * z - Δp) + d * (Δm * z⁻¹ - Δm) := by
      field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left c1 hb, mul_le_mul_of_nonneg_left c2 hd]
  have hR : (1 - z) * (d * Δm - b * Δp * z) / z ≤ g * ((1 - z) * (mu - lt * z) / z) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hz.le
    have h1 : d * Δm - b * Δp * z ≤ g * (mu - lt * z) := by
      nlinarith [mul_le_mul_of_nonneg_left hB hz.le]
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hz1)
    calc (1 - z) * (d * Δm - b * Δp * z) ≤ (1 - z) * (g * (mu - lt * z)) := this
      _ = g * ((1 - z) * (mu - lt * z)) := by ring
  exact hL.trans hR

/-- The concave test function gives an upper barrier: `P_y(X T = 0) ≤ z̃(T + δ) ^ g(y)`. -/
private lemma le_exp_log_lbd (N : ℕ) {lam mu e κ : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hmu : mu = lam + e)
    (hκN : κ * (e * N) = lam) (hκ : 0 < κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu))
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (y : Fin (N + 1)) :
    ctmcTransition (sisRateMatrix N lam mu) T y 0 ≤
      Real.exp (Real.log (lbd (mu - (e + 2 * mu * κ)) mu (T + δ)) * gF κ ((y : ℕ) : ℝ)) := by
  set lt := mu - (e + 2 * mu * κ) with hltdef
  have hm : 0 < mu := by linarith
  have hlt : 0 < mu - lt := by
    rw [hltdef]; have : 0 < mu * κ := mul_pos hm hκ; linarith
  set z : ℝ → ℝ := fun s => lbd lt mu (s + δ) with hzdef
  have hz : ∀ s, 0 ≤ s → 0 < z s ∧ z s < 1 := fun s hs =>
    ⟨lbd_pos hm hlt (by linarith), lbd_lt_one hm hlt (by linarith)⟩
  have h := ctmcTransition_mulVec_le hQ hT
    (V := fun s (j : Fin (N + 1)) => Real.exp (Real.log (z s) * gF κ ((j : ℕ) : ℝ)))
    (V' := fun s (j : Fin (N + 1)) => Real.exp (Real.log (z s) * gF κ ((j : ℕ) : ℝ)) *
      ((1 - z s) * (mu - lt * z s) / z s * gF κ ((j : ℕ) : ℝ)))
    (fun s hs j => ?_) (fun s hs j => ?_) y
  · have hP0 : ∀ j, 0 ≤ ctmcTransition (sisRateMatrix N lam mu) T y j :=
      hQ.ctmcTransition_nonneg hT y
    calc ctmcTransition (sisRateMatrix N lam mu) T y 0 =
        ctmcTransition (sisRateMatrix N lam mu) T y 0 *
          Real.exp (Real.log (z 0) * gF κ (((0 : Fin (N + 1)) : ℕ) : ℝ)) := by simp [gF]
      _ ≤ (ctmcTransition (sisRateMatrix N lam mu) T *ᵥ
          fun j : Fin (N + 1) => Real.exp (Real.log (z 0) * gF κ ((j : ℕ) : ℝ))) y := by
          simp only [mulVec, dotProduct]
          exact Finset.single_le_sum (f := fun j => ctmcTransition (sisRateMatrix N lam mu) T y j *
            Real.exp (Real.log (z 0) * gF κ ((j : ℕ) : ℝ)))
            (fun j _ => mul_nonneg (hP0 j) (Real.exp_pos _).le) (Finset.mem_univ 0)
      _ ≤ _ := h
  · have h1 : HasDerivAt z ((1 - z s) * (mu - lt * z s)) s :=
      HasDerivAt.comp_add_const s δ (hasDerivAt_lbd hm hlt (by linarith [hs.1]))
    exact ((h1.log (hz s hs.1).1.ne').mul_const (gF κ ((j : ℕ) : ℝ))).exp
  · have hzs := hz s hs.1
    set ℓ := Real.log (z s) with hℓdef
    have hℓ : ℓ ≤ 0 := Real.log_nonpos hzs.1.le hzs.2.le
    have hzℓ : Real.exp ℓ = z s := Real.exp_log hzs.1
    have hmv := sisRateMatrix_mulVec N lam mu (fun n => Real.exp (ℓ * gF κ (n : ℝ))) j
    rw [hmv]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [h0, gF]
    · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
      have hkN : (k : ℝ) + 1 ≤ N := by
        have := j.isLt; exact_mod_cast (show k + 1 ≤ N by omega)
      rw [hk, Nat.add_sub_cancel]
      push_cast
      obtain ⟨hp0, hp1, hm0, hm1, hA, -, hB⟩ :=
        gF_ineq (y := (k : ℝ) + 1) hκ he hκN (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
          hkN
      rw [add_sub_cancel_right] at hm0 hm1 hA hB
      subst hmu
      have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hb : 0 ≤ lam * ((k : ℝ) + 1) * (1 - ((k : ℝ) + 1) / N) := by
        have : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hN).2 hkN
        have : (0 : ℝ) ≤ k + 1 := by positivity
        have := mul_nonneg (mul_nonneg hl.le this) (sub_nonneg.2 ‹((k : ℝ) + 1) / N ≤ 1›)
        exact this
      have hd : 0 ≤ (lam + e) * ((k : ℝ) + 1) := by positivity
      have hB' : lt * gF κ ((k : ℝ) + 1) - lam * ((k : ℝ) + 1) * (1 - ((k : ℝ) + 1) / N) *
          (gF κ ((k : ℝ) + 1 + 1) - gF κ ((k : ℝ) + 1)) ≤ (lam + e) * gF κ ((k : ℝ) + 1) -
          (lam + e) * ((k : ℝ) + 1) * (gF κ ((k : ℝ) + 1) - gF κ k) := by
        rw [hltdef]; nlinarith
      have hs' := super_step hb hd hp0 hp1 hm0 hm1 hℓ hA hB'
      rw [hzℓ] at hs'
      have e1 : Real.exp (ℓ * gF κ ((k : ℝ) + 1 + 1)) = Real.exp (ℓ * gF κ ((k : ℝ) + 1)) *
          Real.exp (ℓ * (gF κ ((k : ℝ) + 1 + 1) - gF κ ((k : ℝ) + 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (ℓ * gF κ (k : ℝ)) = Real.exp (ℓ * gF κ ((k : ℝ) + 1)) *
          Real.exp (-ℓ * (gF κ ((k : ℝ) + 1) - gF κ k)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]
      have hE := (Real.exp_pos (ℓ * gF κ ((k : ℝ) + 1))).le
      calc _ = Real.exp (ℓ * gF κ ((k : ℝ) + 1)) *
            (lam * ((k : ℝ) + 1) * (1 - ((k : ℝ) + 1) / N) *
              (Real.exp (ℓ * (gF κ ((k : ℝ) + 1 + 1) - gF κ ((k : ℝ) + 1))) - 1) +
            (lam + e) * ((k : ℝ) + 1) *
              (Real.exp (-ℓ * (gF κ ((k : ℝ) + 1) - gF κ k)) - 1)) := by ring
        _ ≤ Real.exp (ℓ * gF κ ((k : ℝ) + 1)) * (gF κ ((k : ℝ) + 1) *
            ((1 - z s) * (lam + e - lt * z s) / z s)) := mul_le_mul_of_nonneg_left hs' hE
        _ = _ := by ring

/-- The mean of the test function decays at least at rate `μ - λ`. -/
private lemma mulVec_gF_le (N : ℕ) {lam mu e κ : ℝ} (he : 0 < e) (hmu : mu = lam + e)
    (hκN : κ * (e * N) = lam) (hκ : 0 < κ) (hQ : IsRateMatrix (sisRateMatrix N lam mu))
    {s : ℝ} (hs : 0 ≤ s) (x : Fin (N + 1)) :
    (ctmcTransition (sisRateMatrix N lam mu) s *ᵥ fun j => gF κ ((j : ℕ) : ℝ)) x ≤
      Real.exp (-e * s) * gF κ ((x : ℕ) : ℝ) := by
  have h := ctmcTransition_mulVec_le hQ hs
    (V := fun u (j : Fin (N + 1)) => Real.exp (-e * u) * gF κ ((j : ℕ) : ℝ))
    (V' := fun u (j : Fin (N + 1)) => Real.exp (-e * u) * -e * gF κ ((j : ℕ) : ℝ))
    (fun u _ j => ?_) (fun u _ j => ?_) x
  · simpa using h
  · have := (((hasDerivAt_id u).const_mul (-e)).exp).mul_const (gF κ ((j : ℕ) : ℝ))
    simpa using this
  · have hmv := sisRateMatrix_mulVec N lam mu (fun n => Real.exp (-e * u) * gF κ (n : ℝ)) j
    rw [hmv]
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [h0, gF]
    · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
      have hkN : (k : ℝ) + 1 ≤ N := by
        have := j.isLt; exact_mod_cast (show k + 1 ≤ N by omega)
      rw [hk, Nat.add_sub_cancel]
      push_cast
      obtain ⟨-, -, -, -, -, hup, -⟩ :=
        gF_ineq (y := (k : ℝ) + 1) hκ he hκN (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
          hkN
      rw [add_sub_cancel_right] at hup
      subst hmu
      have hE := (Real.exp_pos (-e * u)).le
      calc _ = Real.exp (-e * u) * (lam * ((k : ℝ) + 1) * (1 - ((k : ℝ) + 1) / N) *
            (gF κ ((k : ℝ) + 1 + 1) - gF κ ((k : ℝ) + 1)) -
            (lam + e) * ((k : ℝ) + 1) * (gF κ ((k : ℝ) + 1) - gF κ k)) := by ring
        _ ≤ Real.exp (-e * u) * (-e * gF κ ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hup hE
        _ = _ := by ring

/-- The lower bound: Chapman–Kolmogorov at time `s`, the lower barrier on `[s, s + t]`, and
Jensen's inequality for the law of the chain at time `s`. -/
private lemma exp_le_ctmcTransition (N : ℕ) {lam mu e κ : ℝ} (he : 0 < e) (hmu : mu = lam + e)
    (hκN : κ * (e * N) = lam) (hκ : 0 < κ) (hl : 0 ≤ lam)
    (hQ : IsRateMatrix (sisRateMatrix N lam mu)) (x : Fin (N + 1)) {s t a : ℝ} (hs : 0 ≤ s)
    (ht : 0 < t) (ha : Real.exp (-e * s) * gF κ ((x : ℕ) : ℝ) ≤ a) (hκa : κ * a < 1)
    (hr : 3 * κ ≤ -Real.log (lbd lam mu t)) :
    Real.exp (-(-Real.log (lbd lam mu t) * a / (1 - κ * a))) ≤
      ctmcTransition (sisRateMatrix N lam mu) (s + t) x 0 := by
  set Q := sisRateMatrix N lam mu
  have hm : 0 < mu := by linarith
  have he' : 0 < mu - lam := by linarith
  set p := lbd lam mu t
  have hp : 0 < p := lbd_pos hm he' ht
  have hP0 : ∀ y, 0 ≤ ctmcTransition Q s x y := hQ.ctmcTransition_nonneg hs x
  have ha0 : 0 ≤ a :=
    le_trans (mul_nonneg (Real.exp_pos _).le (gF_nonneg hκ.le (Nat.cast_nonneg _))) ha
  have hmean : ∑ y, ctmcTransition Q s x y * gF κ (((y : Fin (N + 1)) : ℕ) : ℝ) ≤ a :=
    le_trans (by simpa [mulVec, dotProduct] using
      mulVec_gF_le N he hmu hκN hκ hQ hs x) ha
  rw [ctmcTransition_add, Matrix.mul_apply]
  calc _ ≤ ∑ y, ctmcTransition Q s x y *
        Real.exp (-(-Real.log p * (((y : Fin (N + 1)) : ℕ) : ℝ))) :=
        exp_le_sum (fun y => ctmcTransition Q s x y) (fun y => (((y : Fin (N + 1)) : ℕ) : ℝ))
          hP0 (hQ.sum_ctmcTransition s x) (fun y => Nat.cast_nonneg _) hκ hr ha0 hκa hmean
    _ ≤ ∑ y, ctmcTransition Q s x y * ctmcTransition Q t y 0 := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hP0 y)
        rw [show -(-Real.log p * (((y : Fin (N + 1)) : ℕ) : ℝ)) =
          Real.log p * (((y : Fin (N + 1)) : ℕ) : ℝ) by ring, ← Real.rpow_def_of_pos hp,
          Real.rpow_natCast]
        exact lbd_pow_le N hl hm he' hQ ht.le y

/-! ### Bounds on the probability for a fixed population size -/

private lemma tendsto_lbd {a m : ℝ} (hm : 0 < m) (he : 0 < m - a) :
    Tendsto (lbd a m) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => -(m - a) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hE : Tendsto (fun t => Real.exp (-(m - a) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h := (tendsto_const_nhds (x := m)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hE) |>.div
    ((tendsto_const_nhds (x := m)).sub ((tendsto_const_nhds (x := a)).mul hE))
    (by simp only [mul_zero, sub_zero]; exact hm.ne')
  simp only [sub_zero, mul_one, mul_zero, div_self hm.ne'] at h
  exact h

/-- The upper bound for a fixed population size, letting the auxiliary times go to their
limits. -/
private lemma prob_le_upper (N : ℕ) {lam mu e κ : ℝ} (hl : 0 < lam) (he : 0 < e)
    (hmu : mu = lam + e) (hκN : κ * (e * N) = lam) (hκ : 0 < κ)
    (hQ : IsRateMatrix (sisRateMatrix N lam mu)) (x : Fin (N + 1)) {c w : ℝ}
    (hτ : 0 < (w + c) / e) :
    (ctmcInputMeasure hQ).real {ω | e * (extinctionTime N lam mu x ω).toReal - c ≤ w} ≤
      Real.exp (Real.log (lbd (mu - (e + 2 * mu * κ)) mu ((w + c) / e)) *
        gF κ ((x : ℕ) : ℝ)) := by
  set τ := (w + c) / e with hτdef
  set lt := mu - (e + 2 * mu * κ) with hltdef
  set P := (ctmcInputMeasure hQ).real {ω | e * (extinctionTime N lam mu x ω).toReal - c ≤ w}
  have hm : 0 < mu := by linarith
  have hlt : 0 < mu - lt := by
    rw [hltdef]; have : 0 < mu * κ := mul_pos hm hκ; linarith
  set f : ℝ → ℝ := fun δ => Real.exp (Real.log (lbd lt mu (τ + δ + δ)) * gF κ ((x : ℕ) : ℝ))
  have key : ∀ δ, 0 < δ → ∀ t', 0 ≤ t' → P ≤ f δ + (1 - lbd lam mu t' ^ (x : ℕ)) := by
    intro δ hδ t' ht'
    have h1 := prob_le_ctmcTransition hQ x he hτ.le hδ ht'
    have h2 := le_exp_log_lbd N hl he hmu hκN hκ hQ (T := τ + δ) (by linarith) hδ x
    have h3 := lbd_pow_le N hl.le hm (by linarith) hQ ht' x
    simp only [f]
    linarith
  have hlim1 : Tendsto (fun t' => lbd lam mu t' ^ (x : ℕ)) atTop (𝓝 1) := by
    simpa using (tendsto_lbd hm (by linarith : 0 < mu - lam)).pow (x : ℕ)
  have key2 : ∀ δ, 0 < δ → P ≤ f δ := by
    intro δ hδ
    have h := (tendsto_const_nhds (x := f δ)).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim1)
    simp only [sub_self, add_zero] at h
    exact ge_of_tendsto h ((eventually_ge_atTop 0).mono fun t' ht' => key δ hδ t' ht')
  have hcont : ContinuousAt f 0 := by
    have h1 : ContinuousAt (lbd lt mu) (τ + 0 + 0) := by
      simpa using (hasDerivAt_lbd hm hlt hτ.le).continuousAt
    have h2 : ContinuousAt (fun δ : ℝ => lbd lt mu (τ + δ + δ)) 0 :=
      h1.comp (f := fun δ : ℝ => τ + δ + δ) (by fun_prop)
    have hne : lbd lt mu (τ + 0 + 0) ≠ 0 := by
      simpa using (lbd_pos hm hlt hτ).ne'
    exact Real.continuous_exp.continuousAt.comp
      (f := fun δ => Real.log (lbd lt mu (τ + δ + δ)) * gF κ ((x : ℕ) : ℝ))
      ((h2.log hne).mul continuousAt_const)
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) hcont.tendsto
  have h' := ge_of_tendsto h (eventually_nhdsWithin_of_forall fun δ hδ => key2 δ hδ)
  simpa [f] using h'

/-! ### Asymptotics -/

/-- The scaling identity behind the centring: `exp (-(μ - λ) τ) = μ e^{-w} / ((μ - λ) g(x₀))`. -/
private lemma exp_neg_tau {N : ℕ} {lam mu w : ℝ} (x₀ : ℕ) (hl : 0 < lam) (hm : 0 < mu)
    (he : 0 < mu - lam) (hx : 0 < (x₀ : ℝ)) (hN : 0 < (N : ℝ)) :
    Real.exp (-((mu - lam) * ((w + centring N lam mu x₀) / (mu - lam)))) =
      mu * Real.exp (-w) * (1 / ((mu - lam) * gF (lam / ((mu - lam) * N)) x₀)) := by
  set e := mu - lam with hedef
  have hq : 0 < 1 + e * N / (lam * x₀) := by positivity
  rw [mul_div_cancel₀ _ he.ne']
  have h1 : -(w + centring N lam mu x₀) = -w - Real.log N - (Real.log e + Real.log e) +
      Real.log (1 + e * N / (lam * x₀)) + Real.log mu + Real.log lam := by
    unfold centring; ring
  rw [h1, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_add,
    Real.exp_log hN, Real.exp_log he, Real.exp_log hq, Real.exp_log hm, Real.exp_log hl]
  simp only [gF]
  field_simp
  ring

/-- An upper bound on the centring. -/
private lemma centring_le {N : ℕ} {lam mu : ℝ} (x₀ : ℕ) (hl : 0 < lam) (he : 0 < mu - lam)
    (hx : 0 < (x₀ : ℝ)) (hN : 0 < (N : ℝ)) :
    centring N lam mu x₀ ≤ -Real.log (1 / ((mu - lam) ^ 2 * N)) - Real.log mu - Real.log lam := by
  have hq : 0 ≤ Real.log (1 + (mu - lam) * N / (lam * x₀)) :=
    Real.log_nonneg (by have : 0 ≤ (mu - lam) * N / (lam * x₀) := by positivity
                        linarith)
  have h : Real.log (1 / ((mu - lam) ^ 2 * N)) = -(2 * Real.log (mu - lam) + Real.log N) := by
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) hN.ne', Real.log_pow]
    push_cast; ring
  rw [h]
  unfold centring
  linarith

/-- The lower half of the squeeze. -/
private lemma lower_part (lam mu : ℕ → ℝ) (x₀ : (N : ℕ) → Fin (N + 1))
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N (lam N) (mu N))) {c C : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ N in atTop, c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C)
    (hgap : Tendsto (fun N : ℕ => (mu N - lam N) * Real.sqrt N) atTop atTop)
    (hinit : Tendsto (fun N : ℕ => ((x₀ N : ℕ) : ℝ) * (mu N - lam N)) atTop atTop) (w : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (Real.exp (-Real.exp (-w)))) ∧
      ∀ᶠ N in atTop, f N ≤ (ctmcInputMeasure (hQ N)).real
      {ω | (mu N - lam N) * (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal
          - centring N (lam N) (mu N) (x₀ N) ≤ w} := by
  set e : ℕ → ℝ := fun N => mu N - lam N with he_def
  set x : ℕ → ℝ := fun N => ((x₀ N : ℕ) : ℝ) with hx_def
  set κ : ℕ → ℝ := fun N => lam N / (e N * N) with hκ_def
  set G : ℕ → ℝ := fun N => gF (κ N) (x N) with hG_def
  set c' : ℕ → ℝ := fun N => centring N (lam N) (mu N) (x₀ N) with hc'_def
  set τ : ℕ → ℝ := fun N => (w + c' N) / e N with hτ_def
  set u : ℕ → ℝ := fun N => 1 / (e N ^ 2 * N) with hu_def
  set ρ : ℕ → ℝ := fun N => 1 / (e N * G N) with hρ_def
  set ζ : ℕ → ℝ := fun N => 1 / (e N * Real.sqrt N) with hζ_def
  set P : ℕ → ℝ := fun N => (ctmcInputMeasure (hQ N)).real
      {ω | (mu N - lam N) * (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal
          - centring N (lam N) (mu N) (x₀ N) ≤ w} with hP_def
  -- eventual positivity
  have hpos : ∀ᶠ N in atTop, 0 < e N := (hgap.eventually_gt_atTop 0).mono fun N hN => by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg (N : ℝ))
    simp only [e] at this
    linarith
  have hxe_pos : ∀ᶠ N in atTop, 0 < x N * e N := hinit.eventually_gt_atTop 0
  have hN1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ N :=
    (eventually_ge_atTop 1).mono fun N h => by exact_mod_cast h
  have hE : ∀ᶠ N in atTop, (c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C) ∧ 0 < e N ∧
      0 < x N ∧ (1 : ℝ) ≤ N := by
    filter_upwards [hev, hpos, hxe_pos, hN1] with N h1 h2 h3 h4
    exact ⟨h1, h2, pos_of_mul_pos_left h3 h2.le, h4⟩
  -- basic limits
  have hζ : Tendsto ζ atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hgap).congr fun N => by
    simp [ζ, e, one_div]
  have hxe : Tendsto (fun N => 1 / (x N * e N)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hinit).congr fun N => by simp [x, e, one_div]
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hζ.pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun N => ?_
    simp only [ζ, u, div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (N : ℕ))]
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => lam N * u N) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using hu.const_mul C)
      · filter_upwards [hE] with N hN
        have : 0 < u N := by
          simp only [u]; have := hN.2.1; have : (0 : ℝ) < N := by linarith [hN.2.2.2]
          positivity
        exact mul_nonneg (by linarith [hN.1.1]) this.le
      · filter_upwards [hE] with N hN
        have : 0 < u N := by
          simp only [u]; have := hN.2.1; have : (0 : ℝ) < N := by linarith [hN.2.2.2]
          positivity
        exact mul_le_mul_of_nonneg_right hN.1.2.1 this.le
    have h2 := hxe.add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hE] with N hN
    obtain ⟨-, he, hx, hN⟩ := hN
    have hN0 : (0 : ℝ) < N := by linarith
    simp only [ρ, G, gF, κ, u]
    field_simp
  -- the scaling identity
  have hid : ∀ᶠ N in atTop, Real.exp (-(e N * τ N)) = mu N * Real.exp (-w) * ρ N := by
    filter_upwards [hE] with N hN
    obtain ⟨⟨hl, -, hm, -⟩, he, hx, hN⟩ := hN
    exact exp_neg_tau (x₀ N : ℕ) (by linarith) (by linarith) he hx (by linarith)
  have hE2 : ∀ᶠ N in atTop, 0 < lam N ∧ 0 < mu N ∧ (0 : ℝ) < N ∧ 0 < κ N ∧ 0 < G N ∧
      0 < ρ N ∧ 0 < u N ∧ 0 < ζ N := by
    filter_upwards [hE] with N hN
    obtain ⟨⟨hl, -, hm, -⟩, he, hx, hN⟩ := hN
    have hl' : 0 < lam N := by linarith
    have hm' : 0 < mu N := by linarith
    have hN' : (0 : ℝ) < N := by linarith
    have hκ : 0 < κ N := by simp only [κ]; positivity
    have hG : 0 < G N := by simp only [G, gF]; positivity
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
    refine ⟨hl', hm', hN', hκ, hG, ?_, ?_, ?_⟩
    · simp only [ρ]; positivity
    · simp only [u]; positivity
    · simp only [ζ]; positivity
  have hB : Tendsto (fun N => mu N * Real.exp (-w) * ρ N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hρ.const_mul (C * Real.exp (-w)))
    · filter_upwards [hE2] with N hN
      have := Real.exp_pos (-w)
      have := hN.2.1
      have := hN.2.2.2.2.2.1
      positivity
    · filter_upwards [hE, hE2] with N hN hN'
      have h1 := Real.exp_pos (-w)
      have h2 := hN'.2.2.2.2.2.1
      have := mul_le_mul_of_nonneg_right hN.1.2.2.2 (mul_nonneg h1.le h2.le)
      linarith [show mu N * Real.exp (-w) * ρ N = mu N * (Real.exp (-w) * ρ N) by ring,
        show C * Real.exp (-w) * ρ N = C * (Real.exp (-w) * ρ N) by ring]
  have hτpos : ∀ᶠ N in atTop, 0 < τ N := by
    filter_upwards [hE, hid, hB.eventually (gt_mem_nhds one_pos)] with N hN h1 h2
    have : Real.exp (-(e N * τ N)) < 1 := by rw [h1]; exact h2
    have := Real.exp_lt_one_iff.1 this
    have := hN.2.1
    nlinarith
  -- the lower bound
  set a : ℕ → ℝ := fun N => G N / (1 + G N / Real.sqrt N) with ha_def
  set s' : ℕ → ℝ := fun N => Real.log (1 + G N / Real.sqrt N) / e N with hs_def
  set t : ℕ → ℝ := fun N => τ N - s' N with ht_def
  set p : ℕ → ℝ := fun N => lbd (lam N) (mu N) (t N) with hp_def
  set EL : ℕ → ℝ := fun N => Real.exp (-(mu N - lam N) * t N) with hEL_def
  set XL : ℕ → ℝ := fun N => (1 - p N) / p N * a N / (1 - κ N * a N) with hXL_def
  have hELf : ∀ᶠ N in atTop, EL N = mu N * Real.exp (-w) * (ρ N + ζ N) := by
    filter_upwards [hE, hE2, hid] with N hN hN2 hidN
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, hζ0⟩ := hN2
    have he := hN.2.1
    have hsq := Real.sqrt_pos.2 hN0
    have hq : 0 < 1 + G N / Real.sqrt N := by positivity
    have h1 : -(mu N - lam N) * t N = -(e N * τ N) + Real.log (1 + G N / Real.sqrt N) := by
      change -(e N) * (τ N - Real.log (1 + G N / Real.sqrt N) / e N) = _
      generalize Real.log (1 + G N / Real.sqrt N) = L
      field_simp
      ring
    simp only [EL]
    rw [h1, Real.exp_add, hidN, Real.exp_log hq]
    simp only [ρ, ζ]
    field_simp
  have hEL0 : Tendsto EL atTop (𝓝 0) := by
    have hlim : Tendsto (fun N => C * Real.exp (-w) * (ρ N + ζ N)) atTop (𝓝 0) := by
      simpa using (hρ.add hζ).const_mul (C * Real.exp (-w))
    refine squeeze_zero' (Eventually.of_forall fun N => (Real.exp_pos _).le) ?_ hlim
    filter_upwards [hE, hE2, hELf] with N hN hN2 hELN
    rw [hELN]
    have : 0 ≤ Real.exp (-w) * (ρ N + ζ N) := by
      have := hN2.2.2.2.2.2.1; have := hN2.2.2.2.2.2.2.2; positivity
    have := mul_le_mul_of_nonneg_right hN.1.2.2.2 this
    linarith [show mu N * Real.exp (-w) * (ρ N + ζ N) = mu N * (Real.exp (-w) * (ρ N + ζ N))
      by ring, show C * Real.exp (-w) * (ρ N + ζ N) = C * (Real.exp (-w) * (ρ N + ζ N)) by ring]
  have hκa_le : ∀ᶠ N in atTop, 0 ≤ κ N * a N ∧ κ N * a N ≤ C * ζ N := by
    filter_upwards [hE, hE2] with N hN hN2
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, hζ0⟩ := hN2
    have he := hN.2.1
    have hsq := Real.sqrt_pos.2 hN0
    have ha0 : 0 ≤ a N := by simp only [a]; positivity
    refine ⟨mul_nonneg hκ.le ha0, ?_⟩
    have ha1 : a N ≤ Real.sqrt N := by
      simp only [a]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    have hk : κ N * Real.sqrt N = lam N * ζ N := by
      simp only [κ, ζ]
      have hs2 := Real.mul_self_sqrt hN0.le
      rw [div_mul_eq_mul_div, mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination lam N * e N * hs2
    calc κ N * a N ≤ κ N * Real.sqrt N := mul_le_mul_of_nonneg_left ha1 hκ.le
      _ = lam N * ζ N := hk
      _ ≤ C * ζ N := mul_le_mul_of_nonneg_right hN.1.2.1 hζ0.le
  have hκa : Tendsto (fun N => κ N * a N) atTop (𝓝 0) :=
    squeeze_zero' (hκa_le.mono fun N h => h.1) (hκa_le.mono fun N h => h.2)
      (by simpa using hζ.const_mul C)
  have hELa : ∀ᶠ N in atTop, e N * EL N * a N = mu N * Real.exp (-w) := by
    filter_upwards [hE, hE2, hELf] with N hN hN2 hELN
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, hζ0⟩ := hN2
    have he := hN.2.1
    have hsq := Real.sqrt_pos.2 hN0
    rw [hELN]
    simp only [a, ρ, ζ]
    field_simp
  have htpos : ∀ᶠ N in atTop, 0 < t N := by
    filter_upwards [hE, hEL0.eventually (gt_mem_nhds one_pos)] with N hN h1
    have hneg := Real.exp_lt_one_iff.1 (show EL N < 1 from h1)
    have he := hN.2.1
    change -(e N) * t N < 0 at hneg
    nlinarith
  have hp1 : ∀ᶠ N in atTop, 0 ≤ 1 - p N ∧ 1 - p N ≤ EL N := by
    filter_upwards [hE, hE2, htpos, hEL0.eventually (gt_mem_nhds one_pos)] with N hN hN2 ht h1
    obtain ⟨hl, hm, -⟩ := hN2
    have he := hN.2.1
    have hEL1 : EL N < 1 := h1
    have hEL0' : 0 < EL N := Real.exp_pos _
    have hden := lbd_den_pos hm he ht.le
    have hpl : p N < 1 := lbd_lt_one hm he ht.le
    refine ⟨by linarith, ?_⟩
    have h1mp : 1 - p N = e N * EL N / (mu N - lam N * EL N) := one_sub_lbd hm he ht.le
    change 0 < mu N - lam N * EL N at hden
    rw [h1mp, div_le_iff₀ hden]
    have h2 : EL N * (mu N - lam N * EL N) - e N * EL N = EL N * (lam N * (1 - EL N)) := by
      simp only [e]; ring
    have h3 : 0 ≤ EL N * (lam N * (1 - EL N)) :=
      mul_nonneg hEL0'.le (mul_nonneg hl.le (by linarith))
    linarith
  have hpto : Tendsto p atTop (𝓝 1) := by
    have h := squeeze_zero' (hp1.mono fun N h => h.1) (hp1.mono fun N h => h.2) hEL0
    have h2 := h.const_sub 1
    simp only [sub_zero, sub_sub_cancel] at h2
    exact h2
  have hLo_le : ∀ᶠ N in atTop, Real.exp (-XL N) ≤ P N := by
    filter_upwards [hE, hE2, hτpos, htpos, hELa, hκa.eventually (gt_mem_nhds
      (show (0 : ℝ) < min 1 (Real.exp (-w) / 3) from lt_min one_pos (by positivity)))]
      with N hN hN2 hτ ht hELaN hκaN
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, hζ0⟩ := hN2
    have he := hN.2.1
    have hsq := Real.sqrt_pos.2 hN0
    have hq : 0 < 1 + G N / Real.sqrt N := by positivity
    have ha0 : 0 < a N := by simp only [a]; positivity
    have hκa1 : κ N * a N < 1 := lt_of_lt_of_le hκaN (min_le_left _ _)
    have hκa3 : 3 * (κ N * a N) ≤ Real.exp (-w) := by
      have := lt_of_lt_of_le hκaN (min_le_right _ _); linarith
    have hs0 : 0 ≤ s' N := div_nonneg (Real.log_nonneg (by
      have : 0 ≤ G N / Real.sqrt N := by positivity
      linarith)) he.le
    have hκN : κ N * (e N * N) = lam N := by simp only [κ]; field_simp
    have hpp : 0 < p N := lbd_pos hm he ht
    have hden := lbd_den_pos hm he ht.le
    change 0 < mu N - lam N * EL N at hden
    have h1mp : 1 - p N = e N * EL N / (mu N - lam N * EL N) := one_sub_lbd hm he ht.le
    have hEL0' : 0 < EL N := Real.exp_pos _
    -- the condition on the rate
    have h1pa : Real.exp (-w) ≤ (1 - p N) * a N := by
      rw [h1mp, div_mul_eq_mul_div, hELaN, le_div_iff₀ hden]
      have := Real.exp_pos (-w)
      nlinarith [mul_nonneg this.le (mul_nonneg hl.le hEL0'.le)]
    have hr : 3 * κ N ≤ -Real.log (p N) := by
      have h1 : 1 - p N ≤ -Real.log (p N) := by linarith [Real.log_le_sub_one_of_pos hpp]
      have h2 : 3 * κ N * a N ≤ (1 - p N) * a N := by linarith
      have h3 : 3 * κ N ≤ 1 - p N := le_of_mul_le_mul_right h2 ha0
      linarith
    have ha : Real.exp (-e N * s' N) * gF (κ N) ((x₀ N : ℕ) : ℝ) ≤ a N := by
      have : -e N * s' N = -Real.log (1 + G N / Real.sqrt N) := by
        simp only [s']; field_simp
      rw [this, Real.exp_neg, Real.exp_log hq]
      simp only [a, G, x]
      rw [inv_mul_eq_div]
    have hlow := exp_le_ctmcTransition N he (by simp only [e]; ring) hκN hκ hl.le (hQ N) (x₀ N)
      hs0 ht ha hκa1 hr
    have hst : s' N + t N = (w + c' N) / e N := by simp only [t, τ]; ring
    rw [hst] at hlow
    have hP := ctmcTransition_le_prob (hQ N) (x₀ N) he hτ.le (c := c' N) (w := w)
    refine le_trans ?_ (hlow.trans hP)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hlog : -Real.log (p N) ≤ (1 - p N) / p N := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hpp)
      rw [Real.log_inv] at this
      have e1 : (p N)⁻¹ - 1 = (1 - p N) / p N := by field_simp
      linarith
    have hfac : 0 ≤ a N / (1 - κ N * a N) := div_nonneg ha0.le (by linarith)
    calc -Real.log (p N) * a N / (1 - κ N * a N) = -Real.log (p N) * (a N / (1 - κ N * a N)) :=
          by ring
      _ ≤ (1 - p N) / p N * (a N / (1 - κ N * a N)) := mul_le_mul_of_nonneg_right hlog hfac
      _ = XL N := by simp only [XL]; ring
  have hXL : Tendsto XL atTop (𝓝 (Real.exp (-w))) := by
    have hlam : Tendsto (fun N => lam N / mu N * EL N) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hEL0
      · filter_upwards [hE2] with N hN
        have := hN.1; have := hN.2.1; have := Real.exp_pos (-(mu N - lam N) * t N)
        simp only [EL]; positivity
      · filter_upwards [hE, hE2] with N hN hN2
        have h1 : lam N / mu N ≤ 1 := (div_le_one hN2.2.1).2 (by linarith [hN.2.1])
        have := (Real.exp_pos (-(mu N - lam N) * t N)).le
        simp only [EL]
        nlinarith
    have hlim : Tendsto (fun N => Real.exp (-w) / ((1 - lam N / mu N * EL N) * p N *
        (1 - κ N * a N))) atTop (𝓝 (Real.exp (-w))) := by
      have h := ((hlam.const_sub 1).mul hpto).mul (hκa.const_sub 1)
      simp only [sub_zero, mul_one] at h
      have h2 := (tendsto_const_nhds (x := Real.exp (-w))).div h one_ne_zero
      rw [div_one] at h2
      exact h2
    refine hlim.congr' ?_
    filter_upwards [hE, hE2, htpos, hELa, hκa.eventually (gt_mem_nhds one_pos)]
      with N hN hN2 ht hELaN hκaN
    obtain ⟨hl, hm, -⟩ := hN2
    have he := hN.2.1
    have hpp : 0 < p N := lbd_pos hm he ht
    have hden := lbd_den_pos hm he ht.le
    change 0 < mu N - lam N * EL N at hden
    have h1mp : 1 - p N = e N * EL N / (mu N - lam N * EL N) := one_sub_lbd hm he ht.le
    have hk : 1 - κ N * a N ≠ 0 := by linarith
    simp only [XL]
    rw [h1mp]
    have e1 : e N * EL N / (mu N - lam N * EL N) / p N * a N / (1 - κ N * a N) =
        (e N * EL N * a N) / ((mu N - lam N * EL N) * p N * (1 - κ N * a N)) := by
      field_simp
    rw [e1, hELaN]
    field_simp
  exact ⟨fun N => Real.exp (-XL N), (Real.continuous_exp.tendsto _).comp hXL.neg, hLo_le⟩

/-- The upper half of the squeeze. -/
private lemma upper_part (lam mu : ℕ → ℝ) (x₀ : (N : ℕ) → Fin (N + 1))
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N (lam N) (mu N))) {c C : ℝ} (hc : 0 < c)
    (hev : ∀ᶠ N in atTop, c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C)
    (hgap : Tendsto (fun N : ℕ => (mu N - lam N) * Real.sqrt N) atTop atTop)
    (hinit : Tendsto (fun N : ℕ => ((x₀ N : ℕ) : ℝ) * (mu N - lam N)) atTop atTop) (w : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (Real.exp (-Real.exp (-w)))) ∧
      ∀ᶠ N in atTop, (ctmcInputMeasure (hQ N)).real
      {ω | (mu N - lam N) * (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal
          - centring N (lam N) (mu N) (x₀ N) ≤ w} ≤ f N := by
  set e : ℕ → ℝ := fun N => mu N - lam N with he_def
  set x : ℕ → ℝ := fun N => ((x₀ N : ℕ) : ℝ) with hx_def
  set κ : ℕ → ℝ := fun N => lam N / (e N * N) with hκ_def
  set G : ℕ → ℝ := fun N => gF (κ N) (x N) with hG_def
  set c' : ℕ → ℝ := fun N => centring N (lam N) (mu N) (x₀ N) with hc'_def
  set τ : ℕ → ℝ := fun N => (w + c' N) / e N with hτ_def
  set u : ℕ → ℝ := fun N => 1 / (e N ^ 2 * N) with hu_def
  set ρ : ℕ → ℝ := fun N => 1 / (e N * G N) with hρ_def
  set ζ : ℕ → ℝ := fun N => 1 / (e N * Real.sqrt N) with hζ_def
  set P : ℕ → ℝ := fun N => (ctmcInputMeasure (hQ N)).real
      {ω | (mu N - lam N) * (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal
          - centring N (lam N) (mu N) (x₀ N) ≤ w} with hP_def
  -- eventual positivity
  have hpos : ∀ᶠ N in atTop, 0 < e N := (hgap.eventually_gt_atTop 0).mono fun N hN => by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg (N : ℝ))
    simp only [e] at this
    linarith
  have hxe_pos : ∀ᶠ N in atTop, 0 < x N * e N := hinit.eventually_gt_atTop 0
  have hN1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ N :=
    (eventually_ge_atTop 1).mono fun N h => by exact_mod_cast h
  have hE : ∀ᶠ N in atTop, (c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C) ∧ 0 < e N ∧
      0 < x N ∧ (1 : ℝ) ≤ N := by
    filter_upwards [hev, hpos, hxe_pos, hN1] with N h1 h2 h3 h4
    exact ⟨h1, h2, pos_of_mul_pos_left h3 h2.le, h4⟩
  -- basic limits
  have hζ : Tendsto ζ atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hgap).congr fun N => by
    simp [ζ, e, one_div]
  have hxe : Tendsto (fun N => 1 / (x N * e N)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hinit).congr fun N => by simp [x, e, one_div]
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := hζ.pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun N => ?_
    simp only [ζ, u, div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (N : ℕ))]
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => lam N * u N) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using hu.const_mul C)
      · filter_upwards [hE] with N hN
        have : 0 < u N := by
          simp only [u]; have := hN.2.1; have : (0 : ℝ) < N := by linarith [hN.2.2.2]
          positivity
        exact mul_nonneg (by linarith [hN.1.1]) this.le
      · filter_upwards [hE] with N hN
        have : 0 < u N := by
          simp only [u]; have := hN.2.1; have : (0 : ℝ) < N := by linarith [hN.2.2.2]
          positivity
        exact mul_le_mul_of_nonneg_right hN.1.2.1 this.le
    have h2 := hxe.add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hE] with N hN
    obtain ⟨-, he, hx, hN⟩ := hN
    have hN0 : (0 : ℝ) < N := by linarith
    simp only [ρ, G, gF, κ, u]
    field_simp
  -- the scaling identity
  have hid : ∀ᶠ N in atTop, Real.exp (-(e N * τ N)) = mu N * Real.exp (-w) * ρ N := by
    filter_upwards [hE] with N hN
    obtain ⟨⟨hl, -, hm, -⟩, he, hx, hN⟩ := hN
    exact exp_neg_tau (x₀ N : ℕ) (by linarith) (by linarith) he hx (by linarith)
  have hE2 : ∀ᶠ N in atTop, 0 < lam N ∧ 0 < mu N ∧ (0 : ℝ) < N ∧ 0 < κ N ∧ 0 < G N ∧
      0 < ρ N ∧ 0 < u N ∧ 0 < ζ N := by
    filter_upwards [hE] with N hN
    obtain ⟨⟨hl, -, hm, -⟩, he, hx, hN⟩ := hN
    have hl' : 0 < lam N := by linarith
    have hm' : 0 < mu N := by linarith
    have hN' : (0 : ℝ) < N := by linarith
    have hκ : 0 < κ N := by simp only [κ]; positivity
    have hG : 0 < G N := by simp only [G, gF]; positivity
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
    refine ⟨hl', hm', hN', hκ, hG, ?_, ?_, ?_⟩
    · simp only [ρ]; positivity
    · simp only [u]; positivity
    · simp only [ζ]; positivity
  have hB : Tendsto (fun N => mu N * Real.exp (-w) * ρ N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hρ.const_mul (C * Real.exp (-w)))
    · filter_upwards [hE2] with N hN
      have := Real.exp_pos (-w)
      have := hN.2.1
      have := hN.2.2.2.2.2.1
      positivity
    · filter_upwards [hE, hE2] with N hN hN'
      have h1 := Real.exp_pos (-w)
      have h2 := hN'.2.2.2.2.2.1
      have := mul_le_mul_of_nonneg_right hN.1.2.2.2 (mul_nonneg h1.le h2.le)
      linarith [show mu N * Real.exp (-w) * ρ N = mu N * (Real.exp (-w) * ρ N) by ring,
        show C * Real.exp (-w) * ρ N = C * (Real.exp (-w) * ρ N) by ring]
  have hτpos : ∀ᶠ N in atTop, 0 < τ N := by
    filter_upwards [hE, hid, hB.eventually (gt_mem_nhds one_pos)] with N hN h1 h2
    have : Real.exp (-(e N * τ N)) < 1 := by rw [h1]; exact h2
    have := Real.exp_lt_one_iff.1 this
    have := hN.2.1
    nlinarith
  -- bounds on the centring
  set K : ℝ := w - 2 * Real.log c with hK_def
  have hwc : ∀ᶠ N in atTop, 0 ≤ w + c' N ∧ w + c' N ≤ K - Real.log (u N) := by
    filter_upwards [hE, hE2, hτpos] with N hN hN2 hτ
    obtain ⟨⟨hl, -, hm, -⟩, he, hx, -⟩ := hN
    refine ⟨?_, ?_⟩
    · have h := mul_nonneg he.le hτ.le
      simp only [τ] at h
      rwa [mul_div_cancel₀ _ he.ne'] at h
    · have h1 := centring_le (N := N) (lam := lam N) (mu := mu N) (x₀ N : ℕ) hN2.1 he hx
        hN2.2.2.1
      have h2 : Real.log c ≤ Real.log (lam N) := Real.log_le_log hc hl
      have h3 : Real.log c ≤ Real.log (mu N) := Real.log_le_log hc hm
      simp only [c', K, u]
      linarith
  have hnml : Tendsto (fun N => K * u N + Real.negMulLog (u N)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_negMulLog.tendsto 0).comp hu
    rw [Real.negMulLog_zero] at h1
    simpa using (hu.const_mul K).add h1
  -- the upper bound
  set lt : ℕ → ℝ := fun N => mu N - (e N + 2 * mu N * κ N) with hlt_def
  set Et : ℕ → ℝ := fun N => Real.exp (-(mu N - lt N) * τ N) with hEt_def
  set B' : ℕ → ℝ := fun N => 2 * mu N * lam N * u N * (w + c' N) with hB'_def
  have hUp_le : ∀ᶠ N in atTop, P N ≤ Real.exp (-(G N * (1 - lbd (lt N) (mu N) (τ N)))) := by
    filter_upwards [hE, hE2, hτpos] with N hN hN2 hτ
    obtain ⟨hl, hm, hN0, hκ, hG, -, -, -⟩ := hN2
    have he := hN.2.1
    have hκN : κ N * (e N * N) = lam N := by simp only [κ]; field_simp
    have h1 := prob_le_upper N hl he (by simp only [e]; ring) hκN hκ (hQ N) (x₀ N) hτ
    have hlt : 0 < mu N - lt N := by simp only [lt]; have := mul_pos hm hκ; linarith
    have hz := lbd_pos hm hlt hτ
    refine h1.trans (Real.exp_le_exp.2 ?_)
    change Real.log (lbd (lt N) (mu N) (τ N)) * G N ≤ -(G N * (1 - lbd (lt N) (mu N) (τ N)))
    calc Real.log (lbd (lt N) (mu N) (τ N)) * G N ≤ (lbd (lt N) (mu N) (τ N) - 1) * G N :=
          mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hz) hG.le
      _ = -(G N * (1 - lbd (lt N) (mu N) (τ N))) := by ring
  have hU1 : Tendsto (fun N => 2 * mu N * lam N * u N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hu.const_mul (2 * C * C))
    · filter_upwards [hE2] with N hN
      have := hN.1; have := hN.2.1; have := hN.2.2.2.2.2.2.1
      positivity
    · filter_upwards [hE, hE2] with N hN hN2
      have hu0 := hN2.2.2.2.2.2.2.1
      have h1 : mu N * lam N ≤ C * C :=
        mul_le_mul hN.1.2.2.2 hN.1.2.1 hN2.1.le (by linarith [hN.1.2.2.1, hN2.2.1])
      nlinarith
  have hU2 : Tendsto B' atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hnml.const_mul (2 * C * C))
    · filter_upwards [hE2, hwc] with N hN hw
      have := hN.1; have := hN.2.1; have := hN.2.2.2.2.2.2.1
      simp only [B']
      have := hw.1
      positivity
    · filter_upwards [hE, hE2, hwc] with N hN hN2 hw
      have hu0 := hN2.2.2.2.2.2.2.1
      have h1 : mu N * lam N ≤ C * C :=
        mul_le_mul hN.1.2.2.2 hN.1.2.1 hN2.1.le (by linarith [hN.1.2.2.1, hN2.2.1])
      have h2 : u N * (w + c' N) ≤ K * u N + Real.negMulLog (u N) := by
        simp only [Real.negMulLog]
        nlinarith [hw.2]
      have h3 : 0 ≤ u N * (w + c' N) := mul_nonneg hu0.le hw.1
      have h4 : 0 ≤ mu N * lam N := mul_nonneg hN2.2.1.le hN2.1.le
      simp only [B']
      nlinarith [mul_le_mul h1 h2 h3 (mul_self_nonneg C)]
  have hEtB : ∀ᶠ N in atTop, Et N = mu N * Real.exp (-w) * ρ N * Real.exp (-B' N) := by
    filter_upwards [hE, hE2, hid] with N hN hN2 hidN
    have he := hN.2.1
    have hN0 := hN2.2.2.1
    have h1 : -(mu N - lt N) * τ N = -(e N * τ N) + -B' N := by
      simp only [lt, τ, B', u, κ]
      field_simp
      ring
    simp only [Et]
    rw [h1, Real.exp_add, hidN]
  have hU3 : Tendsto (fun N => lt N / mu N * Et N) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N => (C + 2 * C * (C * C * u N)) / c * (C * Real.exp (-w) * ρ N))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => (C + 2 * C * (C * C * u N)) / c) atTop (𝓝 ((C + 0) / c)) := by
        have := ((hu.const_mul (C * C)).const_mul (2 * C)).const_add C
        simp only [mul_zero] at this
        exact this.div_const c
      simpa using h1.mul (hρ.const_mul (C * Real.exp (-w)))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hE, hE2, hτpos, hEtB, hU2.eventually (gt_mem_nhds one_pos), hwc]
      with N hN hN2 hτ hEtN _ hw
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, -⟩ := hN2
    obtain ⟨⟨hcl, hlC, hcm, hmC⟩, he, hx, -⟩ := hN
    have hB0 : 0 ≤ B' N := by
      simp only [B']; have := hw.1; positivity
    have hEt0 : 0 ≤ Et N := (Real.exp_pos _).le
    have hEtle : Et N ≤ C * Real.exp (-w) * ρ N := by
      rw [hEtN]
      have : Real.exp (-B' N) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h0 : 0 ≤ mu N * Real.exp (-w) * ρ N := by positivity
      calc mu N * Real.exp (-w) * ρ N * Real.exp (-B' N) ≤ mu N * Real.exp (-w) * ρ N * 1 :=
            mul_le_mul_of_nonneg_left this h0
        _ ≤ C * Real.exp (-w) * ρ N := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmC
              (Real.exp_pos _).le) hρ0.le
    have hκle : κ N ≤ C * C * u N := by
      have : κ N = lam N * e N * u N := by simp only [κ, u]; field_simp
      rw [this]
      have : lam N * e N ≤ C * C := mul_le_mul hlC (by simp only [e]; linarith) he.le
        (by linarith)
      exact mul_le_mul_of_nonneg_right this hu0.le
    have hlt : |lt N| ≤ C + 2 * C * (C * C * u N) := by
      have : lt N = lam N - 2 * mu N * κ N := by simp only [lt, e]; ring
      rw [this, abs_le]
      have h1 : 0 ≤ mu N * κ N := by positivity
      have h2 : mu N * κ N ≤ C * (C * C * u N) := mul_le_mul hmC hκle hκ.le (by linarith)
      constructor <;> nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg hEt0]
    have hC0 : 0 ≤ C + 2 * C * (C * C * u N) := le_trans (abs_nonneg _) hlt
    calc |lt N| / mu N * Et N ≤ (C + 2 * C * (C * C * u N)) / c * Et N := by
          refine mul_le_mul_of_nonneg_right ?_ hEt0
          exact div_le_div₀ hC0 hlt hc hcm
      _ ≤ (C + 2 * C * (C * C * u N)) / c * (C * Real.exp (-w) * ρ N) :=
          mul_le_mul_of_nonneg_left hEtle (div_nonneg hC0 hc.le)
  have hXU : Tendsto (fun N => G N * (1 - lbd (lt N) (mu N) (τ N))) atTop
      (𝓝 (Real.exp (-w))) := by
    have hlim : Tendsto (fun N => (1 + 2 * mu N * lam N * u N) * Real.exp (-B' N) *
        Real.exp (-w) * (1 - lt N / mu N * Et N)⁻¹) atTop (𝓝 (Real.exp (-w))) := by
      have hU2' : Tendsto (fun N => -B' N) atTop (𝓝 0) := by simpa using hU2.neg
      have h1 := ((hU1.const_add 1).mul ((Real.continuous_exp.tendsto 0).comp hU2')).mul_const
        (Real.exp (-w))
      have h2 := (hU3.const_sub 1).inv₀ (by norm_num)
      have h3 := h1.mul h2
      simp only [add_zero, Real.exp_zero, mul_one, one_mul, sub_zero, inv_one] at h3
      exact h3
    refine hlim.congr' ?_
    filter_upwards [hE, hE2, hτpos, hEtB] with N hN hN2 hτ hEtN
    obtain ⟨hl, hm, hN0, hκ, hG, hρ0, hu0, -⟩ := hN2
    have he := hN.2.1
    have hlt : 0 < mu N - lt N := by simp only [lt]; have := mul_pos hm hκ; linarith
    have hD := lbd_den_pos hm hlt hτ.le
    rw [one_sub_lbd hm hlt hτ.le]
    change _ = G N * ((mu N - lt N) * Et N / (mu N - lt N * Et N))
    change 0 < mu N - lt N * Et N at hD
    set D := mu N - lt N * Et N with hD_def
    rw [show 1 - lt N / mu N * Et N = D / mu N by simp only [D]; field_simp, inv_div, hEtN]
    simp only [ρ, lt, u, κ]
    field_simp
    ring
  exact ⟨fun N => Real.exp (-(G N * (1 - lbd (lt N) (mu N) (τ N)))),
    (Real.continuous_exp.tendsto _).comp hXU.neg, hUp_le⟩

/-- **Gumbel limit of the extinction time.** Brightwell, House and Luczak (2018), Theorem 1.1 and
Eq. (1.4): let `λ(N)` and `μ(N)` be bounded away from `0` and `∞`, with `(μ - λ) √N → ∞`, and
let the initial states `x₀(N) ∈ {0, …, N}` be deterministic with `x₀(N) (μ - λ) → ∞`. Then for
every real `w`, the probability that `(μ - λ) T_N - centring` is at most `w` tends to
`exp (-exp (-w))`, the standard Gumbel distribution function `ProbabilityTheory.gumbelCDF 0 1 w`:
the centred and scaled extinction time converges in distribution to the standard Gumbel law.
(`hQ` records that each `sisRateMatrix` is a rate matrix, which holds since the rates are
nonnegative.)

Source: Brightwell, House and Luczak (2018), Theorem 1.1. -/
public theorem tendsto_extinctionTime_gumbel (lam mu : ℕ → ℝ) (x₀ : (N : ℕ) → Fin (N + 1))
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N (lam N) (mu N)))
    (hbdd : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c ≤ lam N ∧ lam N ≤ C ∧ c ≤ mu N ∧ mu N ≤ C)
    (hgap : Tendsto (fun N : ℕ => (mu N - lam N) * Real.sqrt N) atTop atTop)
    (hinit : Tendsto (fun N : ℕ => ((x₀ N : ℕ) : ℝ) * (mu N - lam N)) atTop atTop)
    (w : ℝ) :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (hQ N)).real
      {ω | (mu N - lam N) * (extinctionTime N (lam N) (mu N) (x₀ N) ω).toReal
          - centring N (lam N) (mu N) (x₀ N) ≤ w}) atTop (𝓝 (ProbabilityTheory.gumbelCDF 0 1 w))
    := by
  obtain ⟨c, C, hc, hev⟩ := hbdd
  obtain ⟨f, hf, hfle⟩ := lower_part lam mu x₀ hQ hc hev hgap hinit w
  obtain ⟨g, hg, hgle⟩ := upper_part lam mu x₀ hQ hc hev hgap hinit w
  have hgum : ProbabilityTheory.gumbelCDF 0 1 w = Real.exp (-Real.exp (-w)) := by
    simp [ProbabilityTheory.gumbelCDF]
  rw [hgum]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg hfle hgle

end WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted
