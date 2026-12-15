/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.AbsorptionLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Second moments of martingale functions of a finite Markov chain

For a Markov kernel `K` on a finite type, `expect p g = ∑ s, p(s) g(s)` is the mean of a real
function under a law. A function `M` of the state is a *martingale function* when its mean after
one step from every state is its value there. If the one-step variance of `M` at `s` is at most
`c s`, and a nonnegative potential `Ψ` decreases in mean by at least `c s` in one step from `s`,
then the mean square deviation `(M − M s₀)²` after any number of steps from `s₀` is at most
`Ψ s₀` (`expect_sq_sub_add_le`). With Chebyshev's inequality (`toOuterMeasure_le_expect_sq`) this
gives laws of large numbers for martingale functions without filtrations.
-/

@[expose] public section

namespace MathlibExt.Probability.KernelMartingale

open Finset MathlibExt.Probability.AbsorptionLaw
open scoped ENNReal

variable {S : Type*} [Fintype S]

-- The mean of a real function under a law on a finite type.
noncomputable def expect (p : PMF S) (g : S → ℝ) : ℝ := ∑ s, (p s).toReal * g s

theorem expect_pure (s : S) (g : S → ℝ) : expect (PMF.pure s) g = g s := by
  classical
  unfold expect
  rw [sum_eq_single s (fun b _ hb => by simp [PMF.pure_apply, hb]) (by simp)]
  simp [PMF.pure_apply]

private theorem sum_toReal_eq_one (p : PMF S) : ∑ s, (p s).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun s _ => PMF.apply_ne_top p s, h, ENNReal.toReal_one]

private theorem expect_bind {T : Type*} [Fintype T] (p : PMF S) (K : S → PMF T) (g : T → ℝ) :
    expect (p.bind K) g = expect p fun s => expect (K s) g := by
  unfold expect
  simp_rw [PMF.bind_apply, tsum_fintype]
  rw [show (∑ s', (∑ s, p s * K s s').toReal * g s') =
      ∑ s', ∑ s, (p s).toReal * ((K s s').toReal * g s') from
    sum_congr rfl fun s' _ => by
      rw [ENNReal.toReal_sum fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _), sum_mul]
      exact sum_congr rfl fun s _ => by rw [ENNReal.toReal_mul]; ring]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [mul_sum]

-- The mean of `g` under the image of `p` by `f` is the mean of `g ∘ f` under `p`.
theorem expect_map {T : Type*} [Fintype T] (p : PMF S) (f : S → T)
    (g : T → ℝ) : expect (PMF.map f p) g = expect p fun s => g (f s) := by
  rw [← PMF.bind_pure_comp, expect_bind]
  simp only [Function.comp, expect_pure]

theorem expect_add (p : PMF S) (f g : S → ℝ) :
    expect p (fun s => f s + g s) = expect p f + expect p g := by
  unfold expect; rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring

private theorem expect_sub (p : PMF S) (f g : S → ℝ) :
    expect p (fun s => f s - g s) = expect p f - expect p g := by
  unfold expect; rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring

private theorem expect_const (p : PMF S) (c : ℝ) : expect p (fun _ => c) = c := by
  unfold expect; rw [← sum_mul, sum_toReal_eq_one, one_mul]

private theorem expect_mul_const (p : PMF S) (f : S → ℝ) (c : ℝ) :
    expect p (fun s => f s * c) = expect p f * c := by
  unfold expect; rw [sum_mul]; exact sum_congr rfl fun s _ => by ring

theorem expect_nonneg (p : PMF S) {f : S → ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ expect p f :=
  sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (h s)

omit [Fintype S] in
/-- The last-step decomposition of the law after `k + 1` steps. -/
private theorem iterLaw_succ' (K : S → PMF S) (k : ℕ) (s : S) :
    iterLaw K (k + 1) s = (iterLaw K k s).bind K := by
  induction k generalizing s with
  | zero => simp [iterLaw, PMF.pure_bind, PMF.bind_pure]
  | succ k ih =>
    change (K s).bind (iterLaw K (k + 1)) = (iterLaw K (k + 1) s).bind K
    rw [show iterLaw K (k + 1) s = (K s).bind (iterLaw K k) from rfl, PMF.bind_bind]
    exact congrArg _ (funext ih)

private theorem expect_mono_support (p : PMF S) {f g : S → ℝ} (h : ∀ s ∈ p.support, f s ≤ g s) :
    expect p f ≤ expect p g := by
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h s hs) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hs
    simp [hs]

private theorem expect_congr_support (p : PMF S) {f g : S → ℝ} (h : ∀ s ∈ p.support, f s = g s) :
    expect p f = expect p g :=
  le_antisymm (expect_mono_support p fun s hs => (h s hs).le)
    (expect_mono_support p fun s hs => (h s hs).ge)

omit [Fintype S] in
-- A property closed under the steps of `K` holds on the support of the law after `k` steps.
theorem mem_support_iterLaw {K : S → PMF S} {P : S → Prop}
    (hP : ∀ s, P s → ∀ s' ∈ (K s).support, P s') :
    ∀ k s, P s → ∀ s' ∈ (iterLaw K k s).support, P s' := by
  intro k
  induction k with
  | zero =>
    intro s hs s' hs'
    change s' ∈ (PMF.pure s).support at hs'
    rw [(PMF.mem_support_pure_iff _ _).mp hs']; exact hs
  | succ k ih =>
    intro s hs s' hs'
    change s' ∈ ((K s).bind (iterLaw K k)).support at hs'
    rw [PMF.mem_support_bind_iff] at hs'
    obtain ⟨s₁, h₁, h₂⟩ := hs'
    exact ih s₁ (hP s hs s₁ h₁) s' h₂

/-- **Mean square deviation of a martingale function of a finite Markov chain.** Let $K$ be a
Markov kernel on a finite type $S$, write $E_p[f] = \sum_s p(s) f(s)$ for the mean of
$f : S \to \mathbb R$ under a law $p$, and let $p_k$ be the law of the state after $k$ steps of $K$
from a state $s_0$. Let $P$ be a property of states that every step keeps ($P(s)$ and
$K(s)(s') > 0$ imply $P(s')$), and let $M, c, \Psi : S \to \mathbb R$ satisfy, at every state $s$
with $P(s)$: $E_{K(s)}[M] = M(s)$, $E_{K(s)}[(M - M(s))^2] \le c(s)$ and
$E_{K(s)}[\Psi] \le \Psi(s) - c(s)$. If $P(s_0)$, then for every $k$,
$E_{p_k}[(M - M(s_0))^2] + E_{p_k}[\Psi] \le \Psi(s_0)$.

Source: derived here, by induction on $k$ from the identity
$E_{K(s)}[(M - M(s_0))^2] = (M(s) - M(s_0))^2 + E_{K(s)}[(M - M(s))^2]$, valid when
$E_{K(s)}[M] = M(s)$. -/
theorem expect_sq_sub_add_le (K : S → PMF S) (P : S → Prop)
    (hP : ∀ s, P s → ∀ s' ∈ (K s).support, P s') (M c Ψ : S → ℝ)
    (hM : ∀ s, P s → expect (K s) M = M s)
    (hc : ∀ s, P s → expect (K s) (fun s' => (M s' - M s) ^ 2) ≤ c s)
    (hΨ : ∀ s, P s → expect (K s) Ψ ≤ Ψ s - c s) (s₀ : S) (hs₀ : P s₀) (k : ℕ) :
    expect (iterLaw K k s₀) (fun s => (M s - M s₀) ^ 2) + expect (iterLaw K k s₀) Ψ ≤ Ψ s₀ := by
  induction k with
  | zero => simp [iterLaw, expect_pure]
  | succ k ih =>
    rw [iterLaw_succ', expect_bind, expect_bind]
    have hstep : ∀ s, P s →
        expect (K s) (fun s' => (M s' - M s₀) ^ 2) ≤ (M s - M s₀) ^ 2 + c s := by
      intro s hs
      have hexp : expect (K s) (fun s' => (M s' - M s₀) ^ 2) =
          expect (K s) (fun s' => (M s' - M s) ^ 2) + (M s - M s₀) ^ 2 := by
        have h1 : (fun s' => (M s' - M s₀) ^ 2) = fun s' =>
            ((M s' - M s) ^ 2 + (M s - M s₀) ^ 2) + (M s' * (2 * (M s - M s₀)) -
              M s * (2 * (M s - M s₀))) := by
          funext s'; ring
        rw [h1, expect_add, expect_add, expect_const, expect_sub, expect_mul_const, hM s hs,
          expect_const]
        ring
      rw [hexp]
      linarith [hc s hs]
    have hsupp := mem_support_iterLaw hP k s₀ hs₀
    calc expect (iterLaw K k s₀) (fun s => expect (K s) (fun s' => (M s' - M s₀) ^ 2)) +
          expect (iterLaw K k s₀) (fun s => expect (K s) Ψ)
        ≤ expect (iterLaw K k s₀) (fun s => (M s - M s₀) ^ 2 + c s) +
          expect (iterLaw K k s₀) (fun s => Ψ s - c s) :=
          add_le_add (expect_mono_support _ fun s hs => hstep s (hsupp s hs))
            (expect_mono_support _ fun s hs => hΨ s (hsupp s hs))
      _ = expect (iterLaw K k s₀) (fun s => (M s - M s₀) ^ 2) + expect (iterLaw K k s₀) Ψ := by
          rw [expect_add, expect_sub]; ring
      _ ≤ Ψ s₀ := ih

-- **Chebyshev's inequality** for a law on a finite type.
theorem toOuterMeasure_le_expect_sq (p : PMF S) (g : S → ℝ) {a : ℝ} (ha : 0 < a) :
    (p.toOuterMeasure {s | a ≤ |g s|}).toReal ≤ expect p (fun s => g s ^ 2) / a ^ 2 := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun s _ => by
    unfold Set.indicator; split_ifs <;> simp [PMF.apply_ne_top], le_div_iff₀ (by positivity),
    expect, sum_mul]
  refine sum_le_sum fun s _ => ?_
  unfold Set.indicator
  split_ifs with hs
  · have : a ^ 2 ≤ g s ^ 2 := by
      have h := (sq_le_sq₀ ha.le (abs_nonneg _)).mpr hs
      rwa [sq_abs] at h
    exact mul_le_mul_of_nonneg_left this ENNReal.toReal_nonneg
  · simp only [ENNReal.toReal_zero, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end MathlibExt.Probability.KernelMartingale
