/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Tie increments in repeated binary testing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. Vadhan gives
statistical data processing and a hybrid bound for computational distinguishers. The exact gain on
tied prefixes for complementary binary laws is derived here, not a dominance statement for
channels.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedLikelihoodReplication
open Finset
variable {I : Type*}

/-- **Complementary binary likelihoods.** Give a particular pattern with $a$ successes and
$b$ failures the mass $p^a q^b$ under the first hypothesis; swapping $a,b$ gives its mass
under the opposite hypothesis. Probabilities require $q=1-p$ and rates in the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. The source
discusses independent samples of two laws. These explicit likelihoods specialize to complementary
coins. -/
noncomputable def mass (p q : ℝ) (a b : ℕ) := p^a*q^b

private lemma orderMass {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) {a b : ℕ} (le : a ≤ b) :
    mass p q a b ≤ mass p q b a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have cmp := pow_le_pow_left₀ hq hp d
  unfold mass; rw [pow_add,pow_add]; nlinarith [mul_le_mul_of_nonneg_left cmp
    (mul_nonneg (pow_nonneg (hq.trans hp) a) (pow_nonneg hq a))]

/-- **Additional information only at a tie.** For complementary coins with $0≤q≤p$ and
$p+q=1$, sum the larger likelihood at each of the two children of a pattern. Subtract the
larger parent likelihood. The increment is zero unless successes and failures are tied, in
which case it is $(p-q)(pq)^a$. This remains valid for identical and deterministic coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. Proposition
7.14 gives a hybrid upper bound. The exact local gain in optimal unrestricted testing is derived
here. -/
theorem localGain (p q : ℝ) (hq : 0 ≤ q) (hp : q ≤ p) (h1 : p + q = 1) (a b : ℕ) :
    max (mass p q (a+1) b) (mass p q b (a+1)) + max (mass p q a (b+1)) (mass p q (b+1) a) -
      max (mass p q a b) (mass p q b a) = if a=b then (p-q)*(p*q)^a else 0 := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [max_eq_right (orderMass hq hp (by omega)),max_eq_right (orderMass hq hp (by omega)),
      max_eq_right (orderMass hq hp (by omega)),ite_eq_right h.ne]; simp only [mass,pow_succ]
    linear_combination (p^b*q^a)*(h1)
  · rw [max_eq_left (orderMass hq hp (by omega)),max_eq_right (orderMass hq hp (by omega))]
    simp [mass,pow_succ,mul_pow]; linear_combination (p^a*q^a)*h1
  · rw [max_eq_left (orderMass hq hp (by omega)),max_eq_left (orderMass hq hp (by omega)),
      max_eq_left (orderMass hq hp (by omega)),ite_eq_right h.ne']; simp only [mass,pow_succ]
    linear_combination (p^a*q^b)*h1

/-- **Best unrestricted testing score.** For a finite list of patterns with two likelihood
weights, a test chooses the hypothesis with higher weight at each pattern. Its maximum sum
of correctly labelled masses is the sum of the pointwise maxima. With normalized laws and
equal priors, divide this score by two to get Bayesian success probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. The source
studies distinguishers with a time budget. This elementary unrestricted benchmark is used for the
exact comparison. -/
theorem best {X : Type*} (S : Finset X) (f g : X → ℝ) :
    IsGreatest {z | ∃ t : X → Bool, z = ∑ x ∈ S, if t x then f x else g x}
      (∑ x ∈ S, max (f x) (g x)) := by
  classical
  refine ⟨⟨fun x ↦ decide (g x ≤ f x),?_⟩,?_⟩
  · apply sum_congr rfl; intro x _; by_cases le : g x ≤ f x <;> simp [le,max_def]; grind
  · rintro _ ⟨t,rfl⟩; apply sum_le_sum; intro x _; split_ifs <;> grind

/-- **Alternating plateaus for independent repetitions.** The original observations are
indexed by a finite set. Refine each success pattern by one more independent draw from the
same complementary coin experiment. With rates $0≤q≤p$ summing to one, the total gain in
optimal correct mass is zero after an odd number of previous draws. After $2k$ draws it is
$\binom{2k}{k}(p-q)(pq)^k$. With equal prior probabilities for the two hypotheses, the
corresponding gain in success probability is half this mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §7.3.1, Proposition 7.14, pp. 225–226. The
textbook's hybrid bound permits linear growth in sample count. The exact binomial tie
contribution is proved here. -/
theorem plateaus (S : Finset I) (p q : ℝ) (hq : 0 ≤ q) (hp : q ≤ p) (h1 : p + q = 1) :
    let n := S.card; let k := n/2
    let gain := fun T : Finset I ↦
      let a := T.card; let b := n-a
      max (mass p q (a+1) b) (mass p q b (a+1)) + max (mass p q a (b+1)) (mass p q (b+1) a) -
        max (mass p q a b) (mass p q b a)
    (∑ T ∈ S.powerset, gain T) = if n%2=0 then (n.choose k : ℝ)*((p-q)*(p*q)^k) else 0 := by
  classical
  intro n k gain
  by_cases e : n%2=0
  · rw [ite_eq_left e]
    have f (T : Finset I) (h : T ∈ S.powerset) :
        gain T = if T.card=k then (p-q)*(p*q)^k else 0 := by
      have le := card_le_card (mem_powerset.mp h); dsimp only [gain]; rw [localGain p q hq hp h1]
      have tie : T.card = n-T.card ↔ T.card = k := by dsimp [n,k] at *; omega
      by_cases h : T.card=k
      · rw [ite_eq_left (tie.mpr h),ite_eq_left h,h]
      · rw [ite_eq_right (fun v ↦ h (tie.mp v)),ite_eq_right h]
    rw [sum_congr rfl f,← sum_filter,sum_const,nsmul_eq_mul]
    have eq : S.powerset.filter (fun T ↦ T.card=k) = S.powersetCard k := by ext; simp
    rw [eq,card_powersetCard]
  · rw [ite_eq_right e]; apply sum_eq_zero; intro T h
    dsimp only [gain]; rw [localGain p q hq hp h1]
    have ht := card_le_card (mem_powerset.mp h)
    have odd : T.card ≠ n-T.card := by dsimp [n] at *; omega
    rw [ite_eq_right odd]

end MathlibExt.Probability.BoundedLikelihoodReplication
