/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.PoissonLikelihood
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum likelihood estimate of a Poisson rate

A count `X` observed over an exposure `T > 0`, such as a total person-time at risk, is modelled as
Poisson with mean `r * T`, where `r ≥ 0` is a rate. The likelihood of `r` is then
`poissonLik (r * T) X = e^{-rT} (rT)^X / X!`, the probability of the observed count, which is the
kernel `e^{-rT} (rT)^X` times the constant `1 / X!`.

## Main results

* `exp_neg_mul_pow_le`: for a count `n` and a mean `t ≥ 0`, `e^{-t} t^n ≤ e^{-n} n^n`; the
  inequality is strict for `t ≠ n` (`exp_neg_mul_pow_lt`).
* `sep_isMaxOn_exp_neg_mul_pow`: over rates `r ≥ 0`, the only maximizer of the kernel
  `e^{-rT} (rT)^X` is `r = X / T`, the boundary rate `0` when `X = 0`.
* `sep_isMaxOn_poissonLik_mul`: the same for the likelihood `poissonLik (r * T) X`.
* `exists_isMaxOn_poissonLik_mul_Ioi_iff`: over positive rates `r > 0` only, the likelihood has a
  maximizer if and only if `X > 0`.
* `pi_poissonMeasure_real_singleton_pair`: the joint law of two independent Poisson counts with
  means `μ₁` and `μ₂` gives the pair `(X₁, X₂)` the probability
  `poissonLik μ₁ X₁ * poissonLik μ₂ X₂`.
-/

@[expose] public section

open Real Set
open scoped Nat NNReal

namespace MathlibExt.Probability.Statistics.PoissonLikelihood

/-- A strict inequality against `f a` at every other point of `s` makes `a` the only maximizer
of `f` on `s`. -/
private theorem isMaxOn_iff_eq_of_forall_lt {α : Type*} {f : α → ℝ} {s : Set α} {a x : α}
    (ha : a ∈ s) (hlt : ∀ y ∈ s, y ≠ a → f y < f a) (hx : x ∈ s) :
    IsMaxOn f s x ↔ x = a := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    by_contra hne
    exact (hlt x hx hne).not_ge (h a ha)
  · rintro rfl y hy
    rcases eq_or_ne y x with rfl | hne
    · exact le_rfl
    · exact (hlt y hy hne).le

/-- A strict inequality against `f a` at every other point of `s ∋ a` makes `{a}` the set of
maximizers of `f` on `s`. -/
private theorem sep_isMaxOn_eq_singleton {α : Type*} {f : α → ℝ} {s : Set α} {a : α}
    (ha : a ∈ s) (hlt : ∀ y ∈ s, y ≠ a → f y < f a) : {x ∈ s | IsMaxOn f s x} = {a} := by
  ext x
  simp only [mem_sep_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact (isMaxOn_iff_eq_of_forall_lt ha hlt hx).mp h
  · rintro rfl
    exact ⟨ha, (isMaxOn_iff_eq_of_forall_lt ha hlt ha).mpr rfl⟩

theorem poissonLik_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (o : ℕ) : 0 ≤ poissonLik μ o := by
  unfold poissonLik
  positivity

theorem poissonLik_natCast_self_pos (X : ℕ) : 0 < poissonLik X X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp [poissonLik]
  · exact poissonLik_pos (Nat.cast_pos.mpr hX) X

theorem continuous_poissonLik (o : ℕ) : Continuous fun μ : ℝ => poissonLik μ o := by
  unfold poissonLik
  fun_prop

/-- **Likelihood of two independent Poisson counts.** For nonnegative means `μ₁` and `μ₂`, the
joint law of independent Poisson counts with means `μ₁` and `μ₂` gives the pair of counts
`(X₁, X₂)` the probability `poissonLik μ₁ X₁ * poissonLik μ₂ X₂`. -/
theorem pi_poissonMeasure_real_singleton_pair (μ₁ μ₂ : ℝ≥0) (X₁ X₂ : ℕ) :
    (MeasureTheory.Measure.pi fun i => ProbabilityTheory.poissonMeasure (![μ₁, μ₂] i)).real
        {![X₁, X₂]} = poissonLik μ₁ X₁ * poissonLik μ₂ X₂ := by
  rw [pi_poissonMeasure_real_singleton, Fin.prod_univ_two]
  rfl

theorem exp_neg_mul_pow_lt (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (htn : t ≠ n) :
    exp (-t) * t ^ n < exp (-(n : ℝ)) * (n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, exp_zero, pow_zero, mul_one] at htn ⊢
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr (lt_of_le_of_ne ht (Ne.symm htn)))
  · -- With `u = t / n ≠ 1`, `u < e^{u - 1}`, so `t^n = n^n u^n < n^n e^{t - n}`.
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu : 0 ≤ t / n := div_nonneg ht hn'.le
    have hne : t / n - 1 ≠ 0 := by
      intro h
      apply htn
      rw [sub_eq_zero, div_eq_one_iff_eq hn'.ne'] at h
      exact h
    have h1 : t / n < exp (t / n - 1) := by linarith [add_one_lt_exp hne]
    have h2 : t ^ n < (n : ℝ) ^ n * exp (t - n) := by
      calc t ^ n = (n : ℝ) ^ n * (t / n) ^ n := by
              rw [← mul_pow, mul_div_cancel₀ t hn'.ne']
        _ < (n : ℝ) ^ n * exp (t / n - 1) ^ n :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h1 hu (Nat.pos_iff_ne_zero.mp hn))
                (pow_pos hn' n)
        _ = (n : ℝ) ^ n * exp (t - n) := by
              rw [← exp_nat_mul, mul_sub, mul_div_cancel₀ t hn'.ne', mul_one]
    calc exp (-t) * t ^ n < exp (-t) * ((n : ℝ) ^ n * exp (t - n)) :=
          mul_lt_mul_of_pos_left h2 (exp_pos _)
      _ = exp (-(n : ℝ)) * (n : ℝ) ^ n := by
          rw [mul_left_comm, ← exp_add, show -t + (t - n) = -(n : ℝ) by ring, mul_comm]

/-- **The Poisson kernel is largest at the count.** For a count `n` and a mean `t ≥ 0`,
`e^{-t} t^n ≤ e^{-n} n^n`. The strict inequality for `t ≠ n` is `exp_neg_mul_pow_lt`. -/
theorem exp_neg_mul_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) * t ^ n ≤ exp (-(n : ℝ)) * (n : ℝ) ^ n := by
  rcases eq_or_ne t n with rfl | htn
  · exact le_rfl
  · exact (exp_neg_mul_pow_lt n ht htn).le

theorem exp_neg_mul_pow_mul_lt {T : ℝ} (hT : 0 < T) (X : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hrX : r ≠ X / T) :
    exp (-(r * T)) * (r * T) ^ X < exp (-(X / T * T)) * (X / T * T) ^ X := by
  rw [div_mul_cancel₀ (X : ℝ) hT.ne']
  refine exp_neg_mul_pow_lt X (mul_nonneg hr hT.le) fun h => hrX ?_
  rw [eq_div_iff hT.ne']
  exact h

theorem isMaxOn_exp_neg_mul_pow_iff {T : ℝ} (hT : 0 < T) (X : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsMaxOn (fun r : ℝ => exp (-(r * T)) * (r * T) ^ X) (Ici 0) r ↔ r = X / T :=
  isMaxOn_iff_eq_of_forall_lt (div_nonneg X.cast_nonneg hT.le)
    (fun _ hs hne => exp_neg_mul_pow_mul_lt hT X hs hne) hr

/-- **Maximum likelihood estimate of a Poisson rate.** Let `T > 0` be an exposure and `X` a count.
Over rates `r ≥ 0`, the set of maximizers of the Poisson likelihood kernel `r ↦ e^{-rT} (rT)^X` is
`{X / T}`: the kernel has a maximum at `X / T` and at no other rate. For `X = 0` this is the
boundary rate `0`. -/
theorem sep_isMaxOn_exp_neg_mul_pow {T : ℝ} (hT : 0 < T) (X : ℕ) :
    {r ∈ Ici (0 : ℝ) | IsMaxOn (fun r : ℝ => exp (-(r * T)) * (r * T) ^ X) (Ici 0) r} =
      {(X : ℝ) / T} :=
  sep_isMaxOn_eq_singleton (div_nonneg X.cast_nonneg hT.le)
    fun _ hs hne => exp_neg_mul_pow_mul_lt hT X hs hne

theorem poissonLik_mul_lt {T : ℝ} (hT : 0 < T) (X : ℕ) {r : ℝ} (hr : 0 ≤ r) (hrX : r ≠ X / T) :
    poissonLik (r * T) X < poissonLik (X / T * T) X := by
  unfold poissonLik
  exact div_lt_div_of_pos_right (exp_neg_mul_pow_mul_lt hT X hr hrX) (by positivity)

theorem poissonLik_mul_le {T : ℝ} (hT : 0 < T) (X : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    poissonLik (r * T) X ≤ poissonLik (X / T * T) X := by
  rcases eq_or_ne r (X / T) with rfl | hrX
  · exact le_rfl
  · exact (poissonLik_mul_lt hT X hr hrX).le

theorem isMaxOn_poissonLik_mul_iff {T : ℝ} (hT : 0 < T) (X : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsMaxOn (fun r : ℝ => poissonLik (r * T) X) (Ici 0) r ↔ r = X / T :=
  isMaxOn_iff_eq_of_forall_lt (div_nonneg X.cast_nonneg hT.le)
    (fun _ hs hne => poissonLik_mul_lt hT X hs hne) hr

/-- **Maximum likelihood estimate of a Poisson rate.** Let `T > 0` be an exposure and `X` a count,
Poisson with mean `r * T`. Over rates `r ≥ 0`, the set of maximizers of the likelihood
`r ↦ poissonLik (r * T) X`, which is `e^{-rT} (rT)^X / X!`, is `{X / T}`: the likelihood has a
maximum at `X / T` and at no other rate. For `X = 0` this is the boundary rate `0`. -/
theorem sep_isMaxOn_poissonLik_mul {T : ℝ} (hT : 0 < T) (X : ℕ) :
    {r ∈ Ici (0 : ℝ) | IsMaxOn (fun r : ℝ => poissonLik (r * T) X) (Ici 0) r} = {(X : ℝ) / T} :=
  sep_isMaxOn_eq_singleton (div_nonneg X.cast_nonneg hT.le)
    fun _ hs hne => poissonLik_mul_lt hT X hs hne

/-- **No maximum likelihood estimate among positive rates for a zero count.** Let `T > 0` be an
exposure and `X` a count, Poisson with mean `r * T`. Over positive rates `r > 0` only, the
likelihood `r ↦ poissonLik (r * T) X` has a maximizer if and only if `X > 0`. -/
theorem exists_isMaxOn_poissonLik_mul_Ioi_iff {T : ℝ} (hT : 0 < T) (X : ℕ) :
    (∃ r ∈ Ioi (0 : ℝ), IsMaxOn (fun r : ℝ => poissonLik (r * T) X) (Ioi 0) r) ↔ 0 < X := by
  constructor
  · rintro ⟨r, hr, hmax⟩
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · -- For `X = 0` the likelihood is `e^{-rT}`, larger at `r / 2` than at `r`.
      have h := isMaxOn_iff.mp hmax (r / 2) (half_pos hr)
      simp only [poissonLik, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        exp_le_exp, neg_le_neg_iff] at h
      have : 0 < r * T := mul_pos hr hT
      linarith
    · exact hX
  · intro hX
    have hpos : 0 < (X : ℝ) / T := div_pos (Nat.cast_pos.mpr hX) hT
    exact ⟨X / T, hpos, ((isMaxOn_poissonLik_mul_iff hT X hpos.le).mpr rfl).of_subset
      Ioi_subset_Ici_self⟩

end MathlibExt.Probability.Statistics.PoissonLikelihood
