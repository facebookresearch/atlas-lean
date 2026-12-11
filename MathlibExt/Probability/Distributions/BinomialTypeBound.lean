/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import MathlibExt.InformationTheory.BinaryRelativeEntropy
import MathlibExt.InformationTheory.MethodOfTypes

/-!
# Type bound for binomial probabilities

For $n \ge 1$ trials, a number of successes $m \le n$ and a success probability $p \in [0, 1]$,
the binomial probability $\binom{n}{m} p^m (1 - p)^{n - m}$ of exactly $m$ successes is at most
$\exp(-n \, d(m/n, p))$, where $d$ is the binary relative entropy in nats.

## Main results

* `ProbabilityTheory.ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy`: the bound for
  every $p \in [0, 1]$, with the extended divergence and $\exp(-\infty) = 0$.
-/

public section

open MathlibExt.InformationTheory.MethodOfTypes Real
open scoped ENNReal

namespace ProbabilityTheory

/- The real form of the type bound under $p = 0 \Rightarrow x = 0$ and $p = 1 \Rightarrow x = 1$,
the conditions under which the binary relative entropy $d(x, p)$ is finite. -/
private theorem choose_mul_pow_mul_pow_le_exp_of_finite {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    (p x : unitInterval) (hx : (x : ℝ) = m / n) (h0 : p = 0 → x = 0) (h1 : p = 1 → x = 1) :
    (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) ≤
      Real.exp (-(n : ℝ) * (MathlibExt.InformationTheory.binaryRelativeEntropy x p).toReal) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  -- the `n`-type over `Bool` with `m` letters `true`
  obtain ⟨s, hct, hcf⟩ : ∃ s : Sym Bool n,
      (s : Multiset Bool).count true = m ∧ (s : Multiset Bool).count false = n - m :=
    ⟨Sym.mk (Multiset.replicate m true + Multiset.replicate (n - m) false)
        (by rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega),
      by simp [Multiset.count_add, Multiset.count_replicate],
      by simp [Multiset.count_add, Multiset.count_replicate]⟩
  obtain ⟨Q, hQt, hQf⟩ : ∃ Q : Bool → ℝ, Q true = p ∧ Q false = 1 - p :=
    ⟨fun b => _root_.cond b (p : ℝ) (1 - (p : ℝ)), rfl, rfl⟩
  have hQ0 : ∀ b, 0 ≤ Q b := by
    intro b
    cases b with
    | false => rw [hQf]; linarith [p.2.2]
    | true => rw [hQt]; exact p.2.1
  have hcard : ((typeClass s).card : ℝ) = n.choose m := by
    have h := card_typeClass_mul_prod_factorial s
    simp only [Fintype.prod_bool, hct, hcf] at h
    have h2 := Nat.choose_mul_factorial_mul_factorial hm
    have hpos : 0 < m.factorial * (n - m).factorial := by positivity
    have hnat : (typeClass s).card = n.choose m := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [h, ← h2, mul_assoc]
    exact_mod_cast hnat
  have hmass : iidProb Q (typeClass s) =
      (n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m) := by
    rw [iidProb_typeClass, hcard]
    simp only [Fintype.prod_bool, hct, hcf, hQt, hQf]
    ring
  have het : empirical s true = x := by
    rw [empirical, hct, hx]
  have hef : empirical s false = 1 - x := by
    rw [empirical, hcf, hx, Nat.cast_sub hm, sub_div, div_self hnR]
  have hsum : ∑ a, empirical s a * log (empirical s a / Q a) =
      (x : ℝ) * log (x / (p : ℝ)) + (1 - (x : ℝ)) * log ((1 - (x : ℝ)) / (1 - (p : ℝ))) := by
    simp only [Fintype.sum_bool, het, hef, hQt, hQf]
  have hbound := iidProb_typeClass_le_exp hn0 s hQ0
  rw [hmass, hsum] at hbound
  rw [MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal x p h0 h1,
    ENNReal.toReal_ofReal']
  set r := (x : ℝ) * log (x / (p : ℝ)) + (1 - (x : ℝ)) * log ((1 - (x : ℝ)) / (1 - (p : ℝ)))
  rcases le_total 0 r with h | h
  · rw [max_eq_left h]
    exact hbound
  · rw [max_eq_right h, mul_zero, Real.exp_zero, ← hmass]
    calc iidProb Q (typeClass s) ≤ iidProb Q (Finset.univ : Finset (Fin n → Bool)) :=
          iidProb_mono hQ0 (Finset.subset_univ _)
      _ = 1 := by
          rw [iidProb_univ, Fintype.sum_bool, hQt, hQf]
          simp

/-- **Type bound for a binomial probability.** Let $n \ge 1$ and $m \le n$ be natural numbers, let
$p \in [0, 1]$ be a success probability and let $x \in [0, 1]$ be the frequency $x = m / n$. Then
$$\binom{n}{m} p^m (1 - p)^{n - m} \le \exp\bigl(-n \, d(x, p)\bigr),$$
an inequality in $[0, \infty]$, where $d(x, p) \in [0, \infty]$ is the binary relative entropy in
nats, the Kullback–Leibler divergence of the Bernoulli law with mean $x$ from the Bernoulli law
with mean $p$: it is $+\infty$ when $p = 0 < x$ or $x < 1 = p$, and otherwise
$x \log(x / p) + (1 - x) \log\bigl((1 - x) / (1 - p)\bigr)$, a term with coefficient $0$ being
$0$. The right side is $\exp(-\infty) = 0$ when $d(x, p) = +\infty$. The frequencies $x = 0$ and
$x = 1$ and the endpoints $p = 0$ and $p = 1$ are included.

The general Lean result is the type-class inequality
`MathlibExt.InformationTheory.MethodOfTypes.iidProb_typeClass_le_exp`.

Source: I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*, Foundations
and Trends in Communications and Information Theory 1(4) (2004), authors' copy
<https://users.renyi.hu/~csiszar/Publications/Information_Theory_and_Statistics:_A_Tutorial.pdf>,
Lemma 2.3, p. 430 (for a distribution $P$ on a finite alphabet and an $n$-type $Q$, the
probability under $P^n$ of the type class of $Q$ is at most $2^{-n D(Q \| P)}$); here for the
alphabet $\{0, 1\}$, with natural logarithms and support mismatches included.

Source: I. Csiszár, "The method of types", IEEE Trans. Inform. Theory 44 (1998), DOI
10.1109/18.720546, <https://ieeexplore.ieee.org/document/720546>: the type-class probability
bound, which main's `MathlibExt.InformationTheory.MethodOfTypes.iidProb_typeClass_le_exp` cites
as Lemma II.2, right half of (II.5); the statement here is its binary case.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge
University Press (2025), DOI: 10.1017/9781108966351. Proposition 1.5, p. 15 of the authors’
prepublication edition (16 August 2024), bounds a multinomial coefficient using its empirical
entropy. The statement here bounds the probability of a binary type.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
lemma ofReal_choose_mul_pow_mul_pow_le_exp_neg_binaryRelativeEntropy {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ n) (p x : unitInterval) (hx : (x : ℝ) = m / n) :
    ENNReal.ofReal ((n.choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ (n - m)) ≤
      EReal.exp (-(((n : ℝ≥0∞) * MathlibExt.InformationTheory.binaryRelativeEntropy x p : ℝ≥0∞) :
        EReal)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hnE : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  by_cases htop : MathlibExt.InformationTheory.binaryRelativeEntropy x p = ∞
  · rw [htop, ENNReal.mul_top hnE, EReal.coe_ennreal_top, EReal.neg_top, EReal.exp_bot]
    refine le_of_eq (ENNReal.ofReal_eq_zero.mpr (le_of_eq ?_))
    rcases (MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff x p).mp htop with
      ⟨hp, hx0⟩ | ⟨hp, hx1⟩
    · have hm0 : m ≠ 0 := by
        rintro rfl
        exact hx0 (Subtype.ext (by simpa using hx))
      have hz : (0 : ℝ) ^ m = 0 := zero_pow hm0
      simp [hp, hz]
    · have hmn : n - m ≠ 0 := by
        intro h
        have hmn' : m = n := by omega
        rw [hmn', div_self hnR] at hx
        exact hx1 (Subtype.ext (by simpa using hx))
      have hz : (0 : ℝ) ^ (n - m) = 0 := zero_pow hmn
      simp [hp, hz]
  · have h0 : p = 0 → x = 0 := fun hp => by
      by_contra hx0
      exact htop
        ((MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff x p).mpr (.inl ⟨hp, hx0⟩))
    have h1 : p = 1 → x = 1 := fun hp => by
      by_contra hx1
      exact htop
        ((MathlibExt.InformationTheory.binaryRelativeEntropy_eq_top_iff x p).mpr (.inr ⟨hp, hx1⟩))
    have hreal := choose_mul_pow_mul_pow_le_exp_of_finite hn hm p x hx h0 h1
    set d := MathlibExt.InformationTheory.binaryRelativeEntropy x p
    have hd : (n : ℝ≥0∞) * d = ENNReal.ofReal ((n : ℝ) * d.toReal) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal htop]
    rw [hd, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg),
      ← EReal.coe_neg, EReal.exp_coe, ← neg_mul]
    exact ENNReal.ofReal_le_ofReal hreal

end ProbabilityTheory
