/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.AbsorptionLaw
public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind

/-!
# Second moments of martingale functions of a finite Markov chain

For a Markov kernel `K` on a finite type `S` carrying a σ-algebra in which singletons are
measurable, `PMF.expect p g = ∑ s, p(s) g(s)` is the mean of a real function `g` under a law `p`
(`PMF.expect_eq_sum`). A function `M` of the state is a *martingale function* when its mean after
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

variable {S : Type*}

/-- The last-step decomposition of the law after `k + 1` steps. -/
private theorem iterLaw_succ' (K : S → PMF S) (k : ℕ) (s : S) :
    iterLaw K (k + 1) s = (iterLaw K k s).bind K := by
  induction k generalizing s with
  | zero => simp [iterLaw, PMF.pure_bind, PMF.bind_pure]
  | succ k ih =>
    change (K s).bind (iterLaw K (k + 1)) = (iterLaw K (k + 1) s).bind K
    rw [show iterLaw K (k + 1) s = (K s).bind (iterLaw K k) from rfl, PMF.bind_bind]
    exact congrArg _ (funext ih)

/-- **Invariants hold along a Markov chain.** Let `K` be a Markov kernel on a type `S` and `P` a
property of states that every step keeps: if `P s` and `K s` charges `s'`, then `P s'`. Then for
every number of steps `k` and every state `s` with `P s`, every state charged by the law of the
state after `k` steps from `s` (`iterLaw K k s`) has `P`.

Source: derived here, by induction on `k`. -/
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

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem expect_add' (p : PMF S) (f g : S → ℝ) :
    p.expect (fun s => f s + g s) = p.expect f + p.expect g := by
  have := Fintype.ofFinite S
  exact PMF.expect_add

private theorem expect_sub (p : PMF S) (f g : S → ℝ) :
    p.expect (fun s => f s - g s) = p.expect f - p.expect g := by
  have := Fintype.ofFinite S
  rw [PMF.expect_eq_sum, PMF.expect_eq_sum, PMF.expect_eq_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

private theorem expect_mul_const (p : PMF S) (f : S → ℝ) (c : ℝ) :
    p.expect (fun s => f s * c) = p.expect f * c := by
  have := Fintype.ofFinite S
  rw [PMF.expect_eq_sum, PMF.expect_eq_sum, sum_mul]
  exact sum_congr rfl fun s _ => by ring

private theorem expect_mono_support (p : PMF S) {f g : S → ℝ}
    (h : ∀ s ∈ p.support, f s ≤ g s) : p.expect f ≤ p.expect g := by
  have := Fintype.ofFinite S
  rw [PMF.expect_eq_sum, PMF.expect_eq_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h s hs) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hs
    simp [hs]

/-- **Mean square deviation of a martingale function of a finite Markov chain.** Let $K$ be a
Markov kernel on a finite type $S$ carrying a σ-algebra in which singletons are measurable, write
$E_p[f] = \sum_s p(s) f(s)$ for the mean of $f : S \to \mathbb R$ under a law $p$ (`PMF.expect`),
and let $p_k$ be the law of the state after $k$ steps of $K$ from a state $s_0$. Let $P$ be a
property of states that every step keeps ($P(s)$ and $K(s)(s') > 0$ imply $P(s')$), and let
$M, c, \Psi : S \to \mathbb R$ satisfy, at every state $s$ with $P(s)$: $E_{K(s)}[M] = M(s)$,
$E_{K(s)}[(M - M(s))^2] \le c(s)$ and $E_{K(s)}[\Psi] \le \Psi(s) - c(s)$. If $P(s_0)$, then for
every $k$, $E_{p_k}[(M - M(s_0))^2] + E_{p_k}[\Psi] \le \Psi(s_0)$.

Source: derived here, by induction on $k$ from the identity
$E_{K(s)}[(M - M(s_0))^2] = (M(s) - M(s_0))^2 + E_{K(s)}[(M - M(s))^2]$, valid when
$E_{K(s)}[M] = M(s)$. -/
theorem expect_sq_sub_add_le (K : S → PMF S) (P : S → Prop)
    (hP : ∀ s, P s → ∀ s' ∈ (K s).support, P s') (M c Ψ : S → ℝ)
    (hM : ∀ s, P s → (K s).expect M = M s)
    (hc : ∀ s, P s → (K s).expect (fun s' => (M s' - M s) ^ 2) ≤ c s)
    (hΨ : ∀ s, P s → (K s).expect Ψ ≤ Ψ s - c s) (s₀ : S) (hs₀ : P s₀) (k : ℕ) :
    (iterLaw K k s₀).expect (fun s => (M s - M s₀) ^ 2) + (iterLaw K k s₀).expect Ψ ≤ Ψ s₀ := by
  have := Fintype.ofFinite S
  induction k with
  | zero => simp [iterLaw, PMF.expect_pure]
  | succ k ih =>
    rw [iterLaw_succ', PMF.expect_bind, PMF.expect_bind]
    have hstep : ∀ s, P s →
        (K s).expect (fun s' => (M s' - M s₀) ^ 2) ≤ (M s - M s₀) ^ 2 + c s := by
      intro s hs
      have hexp : (K s).expect (fun s' => (M s' - M s₀) ^ 2) =
          (K s).expect (fun s' => (M s' - M s) ^ 2) + (M s - M s₀) ^ 2 := by
        have h1 : (fun s' => (M s' - M s₀) ^ 2) = fun s' =>
            ((M s' - M s) ^ 2 + (M s - M s₀) ^ 2) + (M s' * (2 * (M s - M s₀)) -
              M s * (2 * (M s - M s₀))) := by
          funext s'; ring
        rw [h1, expect_add', expect_add', PMF.expect_const, expect_sub, expect_mul_const,
          hM s hs, PMF.expect_const]
        ring
      rw [hexp]
      linarith [hc s hs]
    have hsupp := mem_support_iterLaw hP k s₀ hs₀
    calc (iterLaw K k s₀).expect (fun s => (K s).expect (fun s' => (M s' - M s₀) ^ 2)) +
          (iterLaw K k s₀).expect (fun s => (K s).expect Ψ)
        ≤ (iterLaw K k s₀).expect (fun s => (M s - M s₀) ^ 2 + c s) +
          (iterLaw K k s₀).expect (fun s => Ψ s - c s) :=
          add_le_add (expect_mono_support _ fun s hs => hstep s (hsupp s hs))
            (expect_mono_support _ fun s hs => hΨ s (hsupp s hs))
      _ = (iterLaw K k s₀).expect (fun s => (M s - M s₀) ^ 2) +
            (iterLaw K k s₀).expect Ψ := by
          rw [expect_add', expect_sub]; ring
      _ ≤ Ψ s₀ := ih

/-- **Chebyshev's inequality for a law on a finite type.** Let $p$ be a probability mass function
on a finite type $S$ carrying a σ-algebra in which singletons are measurable, let
$g : S \to \mathbb R$ and let $a > 0$. Then the probability under $p$ of the set
$\{s : a \le |g(s)|\}$ is at most $E_p[g^2] / a^2$, where $E_p$ is the mean under $p$
(`PMF.expect`).

Source: derived here: on that set $a^2 \le g^2$, and $g^2 \ge 0$ elsewhere. -/
theorem toOuterMeasure_le_expect_sq (p : PMF S) (g : S → ℝ) {a : ℝ} (ha : 0 < a) :
    (p.toOuterMeasure {s | a ≤ |g s|}).toReal ≤ p.expect (fun s => g s ^ 2) / a ^ 2 := by
  classical
  have := Fintype.ofFinite S
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun s _ => by
    unfold Set.indicator; split_ifs <;> simp [PMF.apply_ne_top], le_div_iff₀ (by positivity),
    PMF.expect_eq_sum, sum_mul]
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
