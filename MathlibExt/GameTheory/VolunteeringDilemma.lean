/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.GameTheory.MixedNashExistence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The symmetric equilibrium of the volunteering dilemma

There are two actions, volunteer and abstain. The payoff table is public; the independent
randomizations are the players' choices, not draws of private types. Mixed strategies,
expected payoffs and Nash equilibria are those of `MathlibExt.GameTheory.MixedNashExistence`.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.VolunteeringDilemma

open Finset Filter
open scoped Topology
open Convexity (StdSimplex)
open MathlibExt.GameTheory.MixedNashExistence (expectedPayoff IsMixedNash)

/-- **Money earned in the volunteering dilemma.**
For a finite population of $n$ labeled players, fix a player $i$ and a Boolean action for each
player. Volunteering pays $1000$; abstention pays $1500$ if another player volunteers, and
zero otherwise. Utilities are these monetary amounts, viewed as real numbers.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the symmetric equilibrium for its stated monetary rewards.
The Boolean payoff table is defined here. -/
def reward {n : ℕ} (i : Fin n) (a : Fin n → Bool) : ℝ :=
  if a i then 1000 else if a = (fun _ => false) then 0 else 1500

-- Expected payoff of player `i` when each player `j` independently volunteers with weight `s j`.
private def expected {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ a : Fin n → Bool, (∏ j, if a j then s j else 1 - s j) * reward i a

private def weight (p : ℝ) (a : Bool) := if a then p else 1 - p
private def gross (a : Bool) : ℝ := if a then 1000 else 1500

private lemma reward_split {n : ℕ} (i : Fin n) (a : Fin n → Bool) :
    reward i a = gross (a i) - if a = (fun _ => false) then 1500 else 0 := by
  by_cases h : a = (fun _ => false)
  · simp [h, reward, gross]
  · cases h' : a i <;> simp [reward, gross, h, h']

private lemma marginal {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    (∑ a : Fin n → Bool, (∏ j, weight (s j) (a j)) * gross (a i)) =
      s i * 1000 + (1 - s i) * 1500 := by
  let f (j : Fin n) (b : Bool) := weight (s j) b * (if j = i then gross b else 1)
  have he (a : Fin n → Bool) : (∏ j, f j (a j)) = (∏ j, weight (s j) (a j)) * gross (a i) := by
    simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [← he]; rw [← Fintype.prod_sum]
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have hz (j : Fin n) (hj : j ∈ univ.erase i) : (∑ b, f j b) = 1 := by
    simp [f, (mem_erase.mp hj).1, weight]
  rw [prod_congr rfl hz]; simp [f, weight, gross]

private theorem expected_eq_raw {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    expected s i = s i * 1000 + (1 - s i) * 1500 - (∏ j, (1 - s j)) * 1500 := by
  classical
  unfold expected
  simp_rw [reward_split, mul_sub]; rw [sum_sub_distrib, ← marginal s i]
  change _ - _ = (∑ a : Fin n → Bool, (∏ j, if a j then s j else 1 - s j) * gross (a i)) - _
  congr 1
  simp_rw [mul_ite, mul_zero]; simp

private theorem expected_deviation_raw {n : ℕ} (i : Fin n) (p q : ℝ) :
    expected (Function.update (fun _ => p) i q) i =
      q * 1000 + (1 - q) * (1500 * (1 - (1 - p) ^ (n - 1))) := by
  rw [expected_eq_raw, Function.update_self]
  have h : (∏ j : Fin n, (1 - Function.update (fun _ => p) i q j)) =
      (1 - q) * (1 - p) ^ (n - 1) := by
    rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
    have he (j : Fin n) (hj : j ∈ univ.erase i) : 1 - Function.update (fun _ => p) i q j =
        1 - p := by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [prod_congr rfl he]; simp [card_erase_of_mem]
  rw [h]; ring

private lemma weights_false (τ : StdSimplex ℝ Bool) : τ.weights false = 1 - τ.weights true := by
  have h := τ.total_of_fintype; rw [Fintype.sum_bool] at h; linarith

private lemma expectedPayoff_eq_expected {n : ℕ} (σ : Fin n → StdSimplex ℝ Bool) (i : Fin n) :
    expectedPayoff (fun i a => reward i a) σ i = expected (fun j => (σ j).weights true) i := by
  unfold expectedPayoff expected
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  cases a j <;> simp [weights_false]

/-- **Expected payoff at possibly unequal volunteering probabilities.**
For $n$ labeled players, let each player $j$ independently use a probability distribution
$\sigma_j$ on the two actions, volunteering with probability $s_j$. Then the expected
monetary payoff of player $i$ (the product-law expectation `expectedPayoff`) is
$1000s_i+1500(1-s_i)-1500\prod_j(1-s_j)$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for a symmetric equilibrium calculation.
The unequal-probability identity is proved here, not given in the exercise. -/
theorem expected_eq {n : ℕ} (σ : Fin n → StdSimplex ℝ Bool) (i : Fin n) :
    expectedPayoff (fun i a => reward i a) σ i = (σ i).weights true * 1000 +
      (1 - (σ i).weights true) * 1500 - (∏ j, (1 - (σ j).weights true)) * 1500 := by
  rw [expectedPayoff_eq_expected, expected_eq_raw]

/-- **Effect of any unilateral change of mixed strategy.**
Among $n$ labeled players, let every player other than $i$ independently use a distribution
$\sigma$ that volunteers with probability $p$, and let $i$ use a distribution $\tau$ that
volunteers with probability $q$. Then the expected monetary payoff of $i$ is
$1000q+1500(1-q)(1-(1-p)^{n-1})$, where the natural exponent $n-1$ is $\max(n-1,0)$.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the symmetric equilibrium of the monetary game.
The unilateral mixed-deviation formula is proved here. -/
theorem expected_deviation {n : ℕ} (i : Fin n) (σ τ : StdSimplex ℝ Bool) :
    expectedPayoff (fun i a => reward i a) (Function.update (fun _ => σ) i τ) i =
      τ.weights true * 1000 +
        (1 - τ.weights true) * (1500 * (1 - (1 - σ.weights true) ^ (n - 1))) := by
  rw [expectedPayoff_eq_expected]
  have h : (fun j => (Function.update (fun _ => σ) i τ j).weights true) =
      Function.update (fun _ => σ.weights true) i (τ.weights true) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [h, expected_deviation_raw]

-- The symmetric equilibrium condition on a common volunteering weight `p`, with deviations
-- ranging over `[0, 1]`.
private def SymmetricEquilibrium (n : ℕ) (p : ℝ) : Prop :=
  p ∈ Set.Icc 0 1 ∧ ∀ (i : Fin n) (q : ℝ),
    q ∈ Set.Icc 0 1 → expected (Function.update (fun _ => p) i q) i ≤ expected (fun _ => p) i

private lemma test_deviations {n : ℕ} (p : ℝ) : SymmetricEquilibrium n p ↔
    p ∈ Set.Icc 0 1 ∧ ∀ (_i : Fin n) (q : ℝ), q ∈ Set.Icc 0 1 →
      q * 1000 + (1 - q) * (1500 * (1 - (1 - p) ^ (n - 1))) ≤
      p * 1000 + (1 - p) * (1500 * (1 - (1 - p) ^ (n - 1))) := by
  have he (i : Fin n) : expected (fun _ => p) i =
      p * 1000 + (1 - p) * (1500 * (1 - (1 - p) ^ (n - 1))) := by
    simpa only [Function.update_eq_self] using expected_deviation_raw i p p
  simp only [SymmetricEquilibrium, expected_deviation_raw, he]

private lemma indifferent {n : ℕ} (hn : 2 ≤ n) (p : ℝ) : SymmetricEquilibrium n p ↔
    p ∈ Set.Icc 0 1 ∧ (1 - p) ^ (n - 1) = 1 / 3 := by
  rw [test_deviations]; let i : Fin n := ⟨0, by omega⟩
  constructor
  · rintro ⟨hp, h⟩
    have hzero := h i 0 (by constructor <;> norm_num)
    have hone := h i 1 (by constructor <;> norm_num)
    have hn' : n - 1 ≠ 0 := by omega
    have hpos : 0 < p := by
      by_contra! hh; have ep : p = 0 := le_antisymm hh hp.1
      simp [ep] at hone; linarith
    have hlt : p < 1 := by
      by_contra! hh; have ep : p = 1 := le_antisymm hp.2 hh
      simp [ep, zero_pow hn'] at hzero; linarith
    let v := 1500 * (1 - (1 - p) ^ (n - 1))
    change _ ≤ p * 1000 + (1 - p) * v at hzero hone
    have hv : v = 1000 := by
      rcases lt_trichotomy v 1000 with hl | he | hg
      · nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hl)]
      · exact he
      · nlinarith [mul_pos hpos (sub_pos.mpr hg)]
    refine ⟨hp, ?_⟩
    dsimp [v] at hv; linear_combination (-1 / 1500 : ℝ) * hv
  · rintro ⟨hp, h⟩; refine ⟨hp, ?_⟩; intro i q _
    rw [h]; linarith

/-- **Equilibrium volunteering rate.**
For $n\ge2$ participants set $p_n=1-\exp(-\log(3)/(n-1))$, where $\log$ is the natural
logarithm and division is real. For $n=1$ set $p_1=1$; the same default at zero is not a
claim about a zero-player game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the symmetric equilibrium, its two-player rate and its scaled limit.
The closed formula is derived here; the conventions at zero and one are ours. -/
def rate (n : ℕ) : ℝ := if n ≤ 1 then 1 else 1 - Real.exp (-Real.log 3 / ((n : ℝ) - 1))

/-- **Interior rate and probability that all opponents abstain.**
For any integer population size $n\ge2$, the explicit rate $p_n=1-\exp(-\log(3)/(n-1))$
belongs to $(0,1)$. When all players independently use this rate, the probability that none
of one player's $n-1$ opponents volunteers is $1/3$. The natural exponent $n-1$ denotes
$\max(n-1,0)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the symmetric equilibrium and its scaled limit.
The interiority and all-opponents-abstain identity are proved here. -/
theorem survival {n : ℕ} (hn : 2 ≤ n) :
    (1 - rate n) ^ (n - 1) = (1 / 3 : ℝ) ∧ rate n ∈ Set.Ioo 0 1 := by
  have hd : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have hx : -Real.log 3 / ((n : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by linarith) hd
  rw [rate, ite_eq_right (by omega)]
  simp only [sub_sub_cancel, ← Real.exp_nat_mul]
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show ((n : ℝ) - 1) * (-Real.log 3 / ((n : ℝ) - 1)) = -Real.log 3 by field_simp, Real.exp_neg,
      Real.exp_log (by norm_num : (0:ℝ) < 3)]; ring
  · exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr hx),
      by linarith [Real.exp_pos (-Real.log 3 / ((n : ℝ) - 1))]⟩

private theorem symmetricEquilibrium_iff_raw {n : ℕ} (hn : 0 < n) (p : ℝ) :
    SymmetricEquilibrium n p ↔ p = rate n := by
  rcases eq_or_ne n 1 with rfl | hne
  · rw [test_deviations]; simp only [rate, le_refl, ite_true, Nat.sub_self, pow_zero, sub_self,
      mul_zero, add_zero]
    refine ⟨fun h => le_antisymm h.1.2 ?_, ?_⟩
    · have H := h.2 0 1 (by constructor <;> norm_num); linarith
    · rintro rfl; exact ⟨⟨by norm_num, le_rfl⟩, fun _ q hq => by linarith [hq.2]⟩
  have hn' : 2 ≤ n := by omega
  rw [indifferent hn']
  obtain ⟨hpow, hI⟩ := survival hn'
  refine ⟨fun ⟨hp, he⟩ => ?_, ?_⟩
  · have eq := (pow_left_inj₀ (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hI.2.le)
        (by omega : n - 1 ≠ 0)).mp (he.trans hpow.symm)
    linarith
  · rintro rfl; exact ⟨⟨hI.1.le, hI.2.le⟩, hpow⟩

private lemma isMixedNash_iff_raw (n : ℕ) (σ : StdSimplex ℝ Bool) :
    IsMixedNash (fun i a => reward i a) (fun _ : Fin n => σ) ↔
      SymmetricEquilibrium n (σ.weights true) := by
  have he (i : Fin n) : expectedPayoff (fun i a => reward i a) (fun _ => σ) i =
      expected (fun _ => σ.weights true) i := expectedPayoff_eq_expected _ i
  have hd (i : Fin n) (τ : StdSimplex ℝ Bool) :
      expectedPayoff (fun i a => reward i a) (Function.update (fun _ => σ) i τ) i =
        expected (Function.update (fun _ => σ.weights true) i (τ.weights true)) i := by
    rw [expected_deviation, expected_deviation_raw]
  unfold IsMixedNash SymmetricEquilibrium
  simp only [he, hd]
  constructor
  · intro h
    refine ⟨⟨σ.weights_nonneg _, σ.weights_apply_le_one _⟩, fun i q hq => ?_⟩
    simpa using h i (StdSimplex.duple true false hq.1 (sub_nonneg.mpr hq.2) (add_sub_cancel q 1))
  · rintro ⟨_, h⟩ i τ
    exact h i _ ⟨τ.weights_nonneg _, τ.weights_apply_le_one _⟩

/-- **Unique symmetric equilibrium for every positive population.**
Let $n$ be a positive integer and $\sigma$ a probability distribution on the two actions.
The profile in which all $n$ players independently use $\sigma$ is a mixed Nash equilibrium
(no player raises their expected monetary payoff by switching alone to any other
distribution) exactly when $\sigma$ volunteers with probability $p_n$ given by `rate`: $p_1=1$,
and $p_n=1-\exp(-\log(3)/(n-1))$ for $n\ge2$. The uniqueness concerns symmetric profiles only.

Source: Karlin and Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for uniqueness of the symmetric mixed equilibrium.
The formula and the single-player case are proved here, not stated as solutions. -/
theorem symmetricEquilibrium_iff {n : ℕ} (hn : 0 < n) (σ : StdSimplex ℝ Bool) :
    IsMixedNash (fun i a => reward i a) (fun _ : Fin n => σ) ↔ σ.weights true = rate n := by
  rw [isMixedNash_iff_raw, symmetricEquilibrium_iff_raw hn]

/-- **Two-player equilibrium volunteering probability.**
The rate $p_2$ given by `rate` equals $2/3$. By `symmetricEquilibrium_iff`, $p_2$ is the
volunteering probability of the unique symmetric mixed Nash equilibrium for two players.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the two-player probability.
The value $2/3$ is proved here. -/
theorem rate_two : rate 2 = 2 / 3 := by
  have := (survival (n := 2) (by decide)).1
  norm_num at this; linarith

/-- **Limit of the scaled equilibrium volunteering probability.**
Let $p_n$ be given by `rate`: $p_n=1-\exp(-\log(3)/(n-1))$ for $n\ge2$, and $p_0=p_1=1$.
Then $np_n$ tends to the natural logarithm of three as the integer $n$ grows without bound. By
`symmetricEquilibrium_iff`, for $n\ge1$, $p_n$ is the volunteering probability of the unique
symmetric mixed Nash equilibrium of the $n$-player game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Chapter 4, Exercise 4.7, p. 95,
asks for the limit of $np_n$ in the symmetric equilibrium.
The convergence to $\log 3$ is proved here. -/
theorem tendsto_mul_rate : Tendsto (fun n : ℕ => (n : ℝ) * rate n) atTop (𝓝 (Real.log 3)) := by
  let L := Real.log 3
  have hL : 0 < L := Real.log_pos (by norm_num)
  let t (k : ℕ) : ℝ := -L / ((k : ℝ) + 1)
  have ht₀ : Tendsto t atTop (𝓝 0) := by
    simpa [t, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-L)
  have ht : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht₀, .of_forall fun k =>
    div_ne_zero (neg_ne_zero.mpr hL.ne') (by positivity)⟩
  have hs := (Real.hasDerivAt_exp 0).tendsto_slope.comp ht
  have hf := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
  apply (tendsto_add_atTop_iff_nat 2).mp
  have lim := ((tendsto_const_nhds (x := L)).add hf).mul hs
  apply (show Tendsto _ _ (𝓝 L) from by simpa using lim).congr'
  filter_upwards with k
  change (L + L * ((k : ℝ) + 1)⁻¹) * slope Real.exp 0 (t k) = ((k + 2 : ℕ) : ℝ) * rate (k + 2)
  rw [rate, ite_eq_right (by omega), slope_def_field, Real.exp_zero, sub_zero]
  push_cast; rw [show (k : ℝ) + 2 - 1 = k + 1 by ring]
  change _ = (_ + 2) * (1 - Real.exp (t k))
  dsimp [t]; field_simp [hL.ne', show (k : ℝ) + 1 ≠ 0 by positivity]; ring

end MathlibExt.GameTheory.VolunteeringDilemma
