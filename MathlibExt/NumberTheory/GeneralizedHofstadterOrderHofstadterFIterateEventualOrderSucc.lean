/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterFIterateEventuallyLtOfRootPowLt


/-!
# Eventual order of consecutive Hofstadter iterates

This module compares consecutive positive roots using the monotonicity of
`(1 - x) * x^j` on either side of `j / (j + 1)`. Bernoulli inequalities give
integer bounds for these thresholds, and the existing growth-rate comparison
then gives eventual strict order of the corresponding Hofstadter iterates.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 17 (`jis-2026-26.3.3-cor-17`).
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

private lemma weighted_power_order (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ((j : ℝ) / (j + 1) ≤ a → (1 - b) * b ^ j < (1 - a) * a ^ j) ∧
      (b ≤ (j : ℝ) / (j + 1) → (1 - a) * a ^ j < (1 - b) * b ^ j) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_div, pow_zero, mul_one]
    constructor
    · intro _; linarith
    · intro h; linarith
  | succ j =>
    let f : ℝ → ℝ := fun x => (1 - x) * x ^ (j + 1)
    have hd (x : ℝ) : HasDerivAt f
        (x ^ j * ((j + 1 : ℕ) - ((j + 1 : ℕ) + 1) * x)) x := by
      convert ((hasDerivAt_id x).const_sub 1).mul
        ((hasDerivAt_id x).pow (j + 1)) using 1
      · ext y; simp [f, pow_succ]
      · simp [pow_succ]; ring
    have hc : ContinuousOn f (Set.Icc a b) := by
      dsimp [f]; fun_prop
    have hp : 0 < ((j + 1 : ℕ) : ℝ) + 1 := by positivity
    constructor
    · intro h
      apply strictAntiOn_of_deriv_neg (convex_Icc a b) hc ?_
        ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
      intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      apply mul_neg_of_pos_of_neg (pow_pos (ha.trans hx.1) j)
      have ht := (div_le_iff₀ hp).mp h
      push_cast at ht ⊢
      nlinarith [hx.1]
    · intro h
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc ?_
        ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
      intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      apply mul_pos (pow_pos (ha.trans hx.1) j)
      have ht := (le_div_iff₀ hp).mp h
      push_cast at ht ⊢
      nlinarith [hx.2]

private lemma root_thresholds {k : ℕ} {a : ℝ}
    (ha : 0 < a ∧ a ^ k + a - 1 = 0) :
    (∀ j : ℕ, j ^ 2 ≤ k → (j : ℝ) / (j + 1) ≤ a) ∧
      (∀ j : ℕ, k ≤ j → a ≤ (j : ℝ) / (j + 1)) := by
  constructor
  · intro j hj
    by_cases hj0 : j = 0
    · subst j; simpa using ha.1.le
    have hjp : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hden : 0 < (j : ℝ) + 1 := by positivity
    have hsq : (j : ℝ) * j ≤ k := by exact_mod_cast (by simpa [pow_two] using hj)
    have hquot : (j : ℝ) ≤ k / j := (le_div_iff₀ hjp).mpr hsq
    have hn : 0 ≤ 1 / (j : ℝ) := by positivity
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (j : ℝ)) k
    have hbound : (j : ℝ) + 1 ≤ (1 + 1 / (j : ℝ)) ^ k := by
      simp only [mul_one_div] at hb
      linarith
    have hrec := one_div_le_one_div_of_le hden hbound
    have hq : (j : ℝ) / (j + 1) = 1 / (1 + 1 / (j : ℝ)) := by
      field_simp
    rw [← one_div_pow, ← hq] at hrec
    have hdiff : 1 / ((j : ℝ) + 1) = 1 - (j : ℝ) / (j + 1) := by
      field_simp; ring
    rw [hdiff] at hrec
    by_contra! h
    have hp := pow_le_pow_left₀ ha.1.le h.le k
    linarith [ha.2]
  · intro j hj
    have hden : 0 < (j : ℝ) + 1 := by positivity
    have hq : 0 ≤ (j : ℝ) / (j + 1) := by positivity
    have hinv : 1 / ((j : ℝ) + 1) ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ j + 1)
    have hbern := one_add_mul_le_pow (by linarith :
      (-2 : ℝ) ≤ -(1 / ((j : ℝ) + 1))) j
    have heq : 1 + -(1 / ((j : ℝ) + 1)) = (j : ℝ) / (j + 1) := by
      field_simp; ring
    rw [heq] at hbern
    have hlin : 1 + (j : ℝ) * -(1 / ((j : ℝ) + 1)) =
        1 - (j : ℝ) / (j + 1) := by ring
    rw [hlin] at hbern
    have hpow := pow_le_pow_of_le_one hq
      ((div_le_iff₀ hden).mpr (by linarith)) hj
    by_contra! h
    have hp := pow_le_pow_left₀ hq h.le k
    linarith [ha.2]

/-- **Eventual order of iterates of consecutive Hofstadter functions.** Let $k \ge 1$, let $F_k$ be
the generalized Hofstadter function, write $F_k^i$ for its $i$-fold iterate, let $\alpha > 0$ be
a root of $X^k + X - 1$, and let $\alpha' > 0$ be a root of $X^{k+1} + X - 1$. Then for all
sufficiently large $n$, $F_k(n) < F_{k+1}(n)$, $F_{k+1}^{k+1}(n) < F_k^k(n)$ and
$F_{k+1}^{k+2}(n) < F_k^{k+1}(n)$. Moreover, for every $j \ge 0$: if $j/(j+1) \le \alpha$ or
$j^2 \le k$, then $F_{k+1}^{k+j+1}(n) < F_k^{k+j}(n)$ for all sufficiently large $n$; and if
$\alpha' \le j/(j+1)$ or $k < j$, then $F_k^{k+j}(n) < F_{k+1}^{k+j+1}(n)$ for all sufficiently
large $n$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 17 (`jis-2026-26.3.3-cor-17`). -/
public theorem hofstadterF_iterate_eventual_order_succ {k : ℕ} (hk : 1 ≤ k) {α α' : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hα' : 0 < α' ∧ α' ^ (k + 1) + α' - 1 = 0) :
    (∀ᶠ n in atTop, hofstadterF k n < hofstadterF (k + 1) n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 1] n < (hofstadterF k)^[k] n) ∧
      (∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + 2] n < (hofstadterF k)^[k + 1] n) ∧
      (∀ j : ℕ, ((j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) →
        ∀ᶠ n in atTop, (hofstadterF (k + 1))^[k + j + 1] n < (hofstadterF k)^[k + j] n) ∧
      (∀ j : ℕ, (α' ≤ (j : ℝ) / (j + 1) ∨ k < j) →
        ∀ᶠ n in atTop, (hofstadterF k)^[k + j] n < (hofstadterF (k + 1))^[k + j + 1] n)
    := by
  have hk' : 1 ≤ k + 1 := by omega
  have hb1 : α' < 1 := by linarith [pow_pos hα'.1 (k + 1), hα'.2]
  have hab : α < α' := by
    by_contra! h
    have hp := pow_le_pow_left₀ hα'.1.le h k
    have hs : α' ^ (k + 1) < α' ^ k := by
      rw [pow_succ]
      nlinarith [pow_pos hα'.1 k]
    linarith [hα.2, hα'.2]
  have hpa : α ^ k = 1 - α := by linarith [hα.2]
  have hpb : α' ^ (k + 1) = 1 - α' := by linarith [hα'.2]
  have hlo (j : ℕ) (h : (j : ℝ) / (j + 1) ≤ α ∨ j ^ 2 ≤ k) :
      α' ^ (k + j + 1) < α ^ (k + j) := by
    rw [show k + j + 1 = k + 1 + j by omega, pow_add α' (k + 1) j, pow_add α k j, hpa, hpb]
    exact (weighted_power_order j hα.1 hab).1
      (h.elim id ((root_thresholds hα).1 j))
  have hhi (j : ℕ) (h : α' ≤ (j : ℝ) / (j + 1) ∨ k < j) :
      α ^ (k + j) < α' ^ (k + j + 1) := by
    rw [show k + j + 1 = k + 1 + j by omega, pow_add α' (k + 1) j, pow_add α k j, hpa, hpb]
    exact (weighted_power_order j hα.1 hab).2
      (h.elim id (fun hj => (root_thresholds hα').2 j (by omega)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_one] using
      hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk' 1 1 hα hα'
        (by simpa only [pow_one] using hab)
  · exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk' hk (k + 1) k hα' hα
      (by simpa only [Nat.add_zero] using hlo 0 (Or.inr (by simp)))
  · exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk' hk (k + 2) (k + 1) hα' hα
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using
        hlo 1 (Or.inr (by simpa using hk)))
  · intro j hj
    exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk' hk (k + j + 1) (k + j)
      hα' hα (hlo j hj)
  · intro j hj
    exact hofstadterF_iterate_eventually_lt_of_root_pow_lt hk hk' (k + j) (k + j + 1)
      hα hα' (hhi j hj)

end

end MetaMathlibExt
