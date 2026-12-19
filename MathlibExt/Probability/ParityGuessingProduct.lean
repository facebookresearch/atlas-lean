/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Guessing a parity from independent blocks of side information

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170. Vadhan applies parity of blocks to approximately extract
independent bits with bounded biases. The decoder and its optimal prediction probability after
observation of independent side information are separate results proved here.
-/

@[expose] public section
open Finset

namespace ParityGuessingProduct

variable {n : ℕ} {O : Fin n → Type}
local macro "Obs" O:term:arg : term => `((i : _) → $O i)

/-- **Parity of a binary word.** XOR all bits in index order, starting with false for an empty
word. This definition is used both on true bits and on local predictions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, uses parity on blocks. Here parity is the prediction target for
one block of any finite length. -/
def xorBits : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, x => xor (x 0) (xorBits n fun j => x j.succ)

private def sgn (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_xor (n : ℕ) (x : Fin n → Bool) : sgn (xorBits n x) = ∏ i, sgn (x i) := by
  induction n with
  | zero => simp [xorBits, sgn]
  | succ n ih =>
    rw [Fin.prod_univ_succ, xorBits, ← ih]
    cases x 0 <;> cases xorBits n (fun j => x j.succ) <;> norm_num [sgn]

/-- **Single-bit Bayes rule.** Given a finite joint mass table `p(o,b)` and the observation `o`,
guess true exactly when its joint mass is larger. Ties are broken toward false; this needs no
conditional probability at zero-mass observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, treats independent source bits without observation tables. This
decoder with side information is defined here. -/
noncomputable def choose {A : Type} (p : A → Bool → ℝ) (o : A) : Bool :=
  decide (p o false < p o true)

/-- **Single-bit optimal guessing mass.** Sum the larger of the two joint masses at each
possible observation. When the table has mass one this is its best success probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, concerns parity extraction. This is the local Bayesian success
used in the exact guessing formula here. -/
noncomputable def guessMass {A : Type} [Fintype A] (p : A → Bool → ℝ) : ℝ :=
  ∑ o, max (p o false) (p o true)

/-- **Product parity decoder.** For a separate joint mass table `p i` at each index, guess
the XOR of the coordinate Bayes guesses. The observations may have different alphabets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, uses XOR on independent bits. This decoder also uses each
coordinate's individual side information. -/
noncomputable def decoder (p : ∀ i, O i → Bool → ℝ) (o : Obs O) : Bool :=
  xorBits n fun i => choose (p i) (o i)

/-- **Parity cell of an independent product.** For a given observation tuple `o`, sum the
product joint masses over precisely the bit strings of parity `b`. This is joint probability,
not posterior probability divided by the observation mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, assumes independence. The finite likelihood calculation with
product bit-observation pairs is carried out here. -/
noncomputable def cell (p : ∀ i, O i → Bool → ℝ) (o : Obs O) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, if xorBits n x = b then ∏ i, p i (o i) (x i) else 0

private def mass (p : ∀ i, O i → Bool → ℝ) (o : Obs O) := ∏ i, (p i (o i) false + p i (o i) true)
private def delta (p : ∀ i, O i → Bool → ℝ) (o : Obs O) := ∏ i, (p i (o i) false - p i (o i) true)

private theorem both (p : ∀ i, O i → Bool → ℝ) (o : Obs O) (b : Bool) :
    2 * cell p o b = mass p o + sgn b * delta p o := by
  let w (x : Fin n → Bool) := ∏ i, p i (o i) (x i)
  have h₁ : ∑ x, w x = mass p o := by
    rw [← Fintype.prod_sum (fun i b => p i (o i) b)]; simp [mass, add_comm]
  have h₂ : ∑ x, w x * sgn (xorBits n x) = delta p o := by
    simp only [w, sign_xor, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => p i (o i) b * sgn b)]
    simp [delta, sgn, sub_eq_add_neg, add_comm]
  have localEq (x : Fin n → Bool) : 2 * (if xorBits n x = b then w x else 0) =
      w x + sgn b * (w x * sgn (xorBits n x)) := by
    cases b <;> cases xorBits n x <;> simp [sgn] <;> ring
  unfold cell
  change 2 * (∑ x, if xorBits n x = b then w x else 0) = _
  rw [← h₁, ← h₂, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => localEq x

private theorem best_sign (p : ∀ i, O i → Bool → ℝ) (o : Obs O) :
    sgn (decoder p o) * delta p o = |delta p o| := by
  have h (i : Fin n) : sgn (choose (p i) (o i)) * (p i (o i) false - p i (o i) true) =
      |p i (o i) false - p i (o i) true| := by
    by_cases ht : p i (o i) false < p i (o i) true
    · simp [choose, ht, sgn, abs_of_neg (sub_neg.mpr ht)]
    · simp [choose, ht, sgn, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))]
  simp only [decoder, sign_xor, delta, ← prod_mul_distrib, Finset.abs_prod, h]

/-- **Exact cell regret and all ties.** Fix an observation tuple in an independent product of
bit-observation tables. Flipping the product decoder's output loses exactly the product of the
absolute local joint-mass differences. The two parity guesses tie iff *some* local observation
has equal true and false masses. At positive observation mass this is also the posterior tie
criterion; at a null observation both joint scores vanish for a nonnegative product law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, uses block parity for extraction. The regret and exact tie
criterion with observations are proved here. -/
theorem cell_regret (p : ∀ i, O i → Bool → ℝ) (o : Obs O) :
    let loss := ∏ i, |p i (o i) false - p i (o i) true|
    cell p o (decoder p o) - cell p o (!(decoder p o)) = loss ∧
      (cell p o true = cell p o false ↔ ∃ i, p i (o i) false = p i (o i) true) := by
  have hb := best_sign p o
  have h₁ := both p o (decoder p o)
  have h₂ := both p o (!(decoder p o))
  have hn (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
  rw [hn, neg_mul] at h₂
  have hf := both p o false
  have ht := both p o true
  simp [sgn] at hf ht
  constructor
  · rw [← Finset.abs_prod]
    change _ = |delta p o|
    linarith
  · calc
      _ ↔ delta p o = 0 := by constructor <;> intro h <;> linarith
      _ ↔ _ := by simp [delta, prod_eq_zero_iff, sub_eq_zero]

variable [∀ i, Fintype (O i)]

/-- **Exact optimal parity guessing probability.**
Each `p i` is a normalized (and nonnegative, though the proof does not use nonnegativity) joint
mass on a Boolean bit and the finite observation alphabet `O i`. Draw these pairs independently.
Of all deterministic decoders of the full observation tuple, XOR of the local Bayes guesses
attains the largest success mass. Writing `g i` for `guessMass (p i)`, that maximum is
$(1+\prod_i(2g_i-1))/2$, including the empty product case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, gives an extractor error bound for independent bits; it does not
assert this exact product law with side information. -/
theorem optimal (p : ∀ i, O i → Bool → ℝ) (_pos : ∀ i o b, 0 ≤ p i o b)
    (norm : ∀ i, (∑ o, (p i o false + p i o true)) = 1) :
    IsGreatest (Set.range (fun D : (Obs O) → Bool => ∑ o, cell p o (D o)))
      ((1 + ∏ i, (2 * guessMass (p i) - 1)) / 2) ∧
    (∑ o, cell p o (decoder p o)) = (1 + ∏ i, (2 * guessMass (p i) - 1)) / 2 := by
  have hmass : ∑ o, mass p o = 1 := by
    refine (Fintype.prod_sum (fun i x => p i x false + p i x true)).symm.trans ?_
    simp only [norm, prod_const_one]
  have localAdv (i : Fin n) : (∑ o, |p i o false - p i o true|) = 2 * guessMass (p i) - 1 := by
    rw [← norm i, guessMass, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro o _
    rcases le_total (p i o false) (p i o true) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hdelta : (∑ o, |delta p o|) = ∏ i, (2 * guessMass (p i) - 1) := by
    simp only [delta, Finset.abs_prod]
    refine (Fintype.prod_sum (fun i x => |p i x false - p i x true|)).symm.trans ?_
    simp only [localAdv]
  have hbest : (∑ o, cell p o (decoder p o)) = (1 + ∏ i, (2 * guessMass (p i) - 1)) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    rw [mul_comm, mul_sum]
    simp only [both, best_sign, sum_add_distrib, hmass, hdelta]
  refine ⟨⟨⟨decoder p, hbest⟩, ?_⟩, hbest⟩
  rintro _ ⟨D, rfl⟩
  rw [← hbest]
  apply sum_le_sum; intro o _
  by_cases h : D o = decoder p o
  · rw [h]
  · have hn : D o = !(decoder p o) := by cases h₁ : D o <;> cases h₂ : decoder p o <;> simp_all
    rw [hn]; have hr := (cell_regret p o).1
    have hp : 0 ≤ ∏ i, |p i (o i) false - p i (o i) true| := prod_nonneg fun _ _ => abs_nonneg _
    linarith

/-- **Best parity guess after processing the observations.** Only the finite label `h o` is
retained, where `h` may combine all observations and need not act coordinate by coordinate.
For each label `z`, sum the signed product of local false-minus-true masses over its fiber,
obtaining `s z`. The best success mass is $(1+\sum_z |s(z)|)/2$, and it is at most the
unprocessed product formula. Signs can cancel within a fiber, but not between different fibers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, uses block parities without side information. This exact loss
under deterministic processing is derived here. -/
theorem processed {Z : Type} [Fintype Z] [DecidableEq Z] (p : ∀ i, O i → Bool → ℝ)
    (pos : ∀ i o b, 0 ≤ p i o b) (norm : ∀ i, (∑ o, (p i o false + p i o true)) = 1)
    (h : (Obs O) → Z) :
    let s z := ∑ o, if h o = z then ∏ i, (p i (o i) false - p i (o i) true) else 0
    let score (D : Z → Bool) := ∑ o, cell p o (D (h o))
    IsGreatest (Set.range score) ((1 + ∑ z, |s z|) / 2) ∧
      (1 + ∑ z, |s z|) / 2 ≤ (1 + ∏ i, (2 * guessMass (p i) - 1)) / 2 := by
  intro s score
  have hm : (∑ o, mass p o) = 1 := by
    refine (Fintype.prod_sum (fun i x => p i x false + p i x true)).symm.trans ?_
    simp only [norm, prod_const_one]
  have identity (D : Z → Bool) : 2 * score D = 1 + ∑ z, sgn (D z) * s z := by
    simp only [score, mul_sum, both, sum_add_distrib, hm, s, mul_ite, mul_zero]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro o _
    simp [delta]
  let best (z : Z) := decide (s z < 0)
  have signed (z : Z) : sgn (best z) * s z = |s z| := by
    by_cases hz : s z < 0
    · simp [best, hz, sgn, abs_of_neg hz]
    · simp [best, hz, sgn, abs_of_nonneg (le_of_not_gt hz)]
  have attain : score best = (1 + ∑ z, |s z|) / 2 := by
    have hh := identity best; simp_rw [signed] at hh; linarith
  refine ⟨⟨⟨best, attain⟩, ?_⟩, ?_⟩
  · rintro _ ⟨D, rfl⟩
    have bound (z : Z) : sgn (D z) * s z ≤ |s z| := by
      cases D z
      · simpa [sgn] using le_abs_self (s z)
      · simpa [sgn] using neg_le_abs (s z)
    have hh := sum_le_sum (s := univ) fun z _ => bound z
    linarith [identity D]
  · rw [← attain]
    exact (optimal p pos norm).1.2 ⟨best ∘ h, rfl⟩

/-- **Which decoders attain the optimum.** On a finite product of joint tables, a decoder has
exactly the Bayes decoder's total success iff every observation where the two decoders differ
has some coordinate with equal local bit masses. This includes impossible observations and
does not require positive marginal mass everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170. This global equality criterion is for the Bayesian product law
studied here, not the source's extractor construction. -/
theorem ties (p : ∀ i, O i → Bool → ℝ) (D : (Obs O) → Bool) :
    (∑ o, cell p o (decoder p o)) = (∑ o, cell p o (D o)) ↔
      ∀ o, D o ≠ decoder p o → ∃ i, p i (o i) false = p i (o i) true := by
  let loss (o : Obs O) := cell p o (decoder p o) - cell p o (D o)
  have alt (o) (h : D o ≠ decoder p o) : D o = !(decoder p o) := by
    cases h₁ : D o <;> cases h₂ : decoder p o <;> simp_all
  have hl (o) : 0 ≤ loss o := by
    by_cases h : D o = decoder p o
    · simp [loss, h]
    · simp only [loss, alt o h, (cell_regret p o).1]; exact prod_nonneg fun _ _ => abs_nonneg _
  have hz (o) (h : D o ≠ decoder p o) : loss o = 0 ↔ ∃ i, p i (o i) false = p i (o i) true := by
    rw [show loss o = ∏ i, |p i (o i) false - p i (o i) true| by
      simpa only [loss, alt o h] using (cell_regret p o).1]
    simp [prod_eq_zero_iff, sub_eq_zero]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  change (∑ o, loss o) = 0 ↔ _
  rw [sum_eq_zero_iff_of_nonneg (fun o _ => hl o)]
  constructor
  · exact fun h o hd => (hz o hd).1 (h o (mem_univ o))
  · intro h o _; by_cases hd : D o = decoder p o
    · simp [loss, hd]
    · exact (hz o hd).2 (h o hd)

/-- **The one-bit optimum is attained.** For a bit and a finite observed alphabet with joint
masses `p`, the mass of correct guesses by any function of the observation is bounded by
`guessMass p`. The single-bit `choose` decoder attains that value, including ties and unused
observation labels. With normalized nonnegative masses these scores are probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170. The one-bit guessing quantity with side information is justified
here for the product formula. -/
theorem individual {A : Type} [Fintype A] (p : A → Bool → ℝ) :
    (∑ a, p a (choose p a)) = guessMass p ∧ ∀ D : A → Bool, (∑ a, p a (D a)) ≤ guessMass p := by
  constructor
  · apply sum_congr rfl; intro a _
    by_cases h : p a false < p a true
    · simp [choose, h, max_eq_right h.le]
    · simp [choose, h, max_eq_left (le_of_not_gt h)]
  · intro D; apply sum_le_sum; intro a _
    cases D a
    · exact le_max_left ..
    · exact le_max_right ..

/-- **Private coins cannot improve the parity guess.** Allow a decoder to draw a private coin
`r` from a finite probability law independent of the observed blocks. The weighted sum of
its exact parity successes is still at most the optimal deterministic score. The bound makes
no computational limits on either decoder.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Proposition 6.5, p. 170, concerns independent-bit extraction. This optimality extension
is proved here by averaging fixed coin restrictions. -/
theorem private_coins {R : Type} [Fintype R] (μ : R → ℝ) (hμ : ∀ r, 0 ≤ μ r) (h₁ : ∑ r, μ r = 1)
    (p : ∀ i, O i → Bool → ℝ) (pos : ∀ i o b, 0 ≤ p i o b)
    (norm : ∀ i, (∑ o, (p i o false + p i o true)) = 1) (D : R → (Obs O) → Bool) :
    (∑ r, μ r * ∑ o, cell p o (D r o)) ≤ (1 + ∏ i, (2 * guessMass (p i) - 1)) / 2 := by
  let G := (1 + ∏ i, (2 * guessMass (p i) - 1)) / 2
  have ub (r) : (∑ o, cell p o (D r o)) ≤ G := (optimal p pos norm).1.2 ⟨D r, rfl⟩
  calc
    _ ≤ ∑ r, μ r * G := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ub r) (hμ r)
    _ = _ := by rw [← sum_mul, h₁, one_mul]

end ParityGuessingProduct
