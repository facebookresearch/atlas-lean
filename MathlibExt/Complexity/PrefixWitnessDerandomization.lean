/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# Producing witnesses by fixing search coins one at a time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46. The exercise asks for deterministic polynomial-time search
under a class-collapse hypothesis. Here the conditional density loss, number of rounds, and a
finite sampling budget are proved explicitly; deterministic promise evaluation is supplied.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace PrefixWitnessDerandomization

/-- **Mean score after a search prefix.** For a real score `f` on bit strings, a fixed prefix
`p`, and `k` unfixed bits, average `f` on all $2^k$ uniform completions. Only strings of length
`p.length+k` contribute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2), p. 45, hints at a prefix promise problem. This conditional finite score is
defined here. -/
noncomputable def density (f : List Bool → ℝ) (k : ℕ) (p : List Bool) : ℝ :=
  𝔼 r : Fin k → Bool, f (p ++ List.ofFn r)

private theorem avg_bit (F : Bool → ℝ) : (𝔼 b, F b) = (F false + F true) / 2 := by
  simp only [expect, card_univ, Fintype.card_bool, Fintype.sum_bool]
  norm_num [NNRat.smul_def]; ring

/-- **Conditional density splits exactly in half.** For any real leaf score, any prefix and
`k+1` remaining fair bits, the parent density is the arithmetic mean of its two child densities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2), p. 45, hints at fixing prefixes. The conditional identity used to justify
each decision is proved here. -/
theorem split (f : List Bool → ℝ) (k : ℕ) (p : List Bool) :
    density f (k + 1) p = (density f k (p ++ [false]) + density f k (p ++ [true])) / 2 := by
  let E := Fin.consEquiv fun _ : Fin (k + 1) => Bool
  unfold density
  rw [← Fintype.expect_equiv E _ (fun r => f (p ++ List.ofFn r)) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp only [E, Fin.consEquiv_apply, List.ofFn_cons, List.append_assoc, List.singleton_append]
  exact avg_bit _

/-- **Prefix walk with a query log.** With `k+1` remaining coins, ask `O` about the prefix
obtained by appending false and the `k` remaining tail bits. If it answers true take that child;
otherwise append true. At a leaf return the word, logging the queried `(tail length, prefix)`
pairs in chronological order. The walk never calls the score or enumerates completions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2), p. 45, suggests prefix questions. The one-child query rule and its
transcript are specified here. -/
def walk (O : ℕ → List Bool → Bool) : ℕ → List Bool → List Bool × List (ℕ × List Bool)
  | 0, p => (p, [])
  | k + 1, p =>
    let q := p ++ [false]
    let result := walk O k (if O k q then q else p ++ [true])
    (result.1, (k, q) :: result.2)

/-- **The walk fixes exactly the missing coins.** On *any* oracle answers, starting at prefix
`p` with `k` missing bits produces an extension by exactly `k` bits, with exactly `k` queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2), p. 45, hints at prefix decisions. The exact query count is for the
recorded walk here, not a machine running time. -/
theorem walk_length (O : ℕ → List Bool → Bool) (k : ℕ) (p : List Bool) :
    (walk O k p).2.length = k ∧ ∃ s, s.length = k ∧ (walk O k p).1 = p ++ s := by
  induction k generalizing p with
  | zero => exact ⟨rfl, [], rfl, (List.append_nil _).symm⟩
  | succ k ih =>
    cases h : O k (p ++ [false]) <;> simp only [walk, h, Bool.false_eq_true, ite_false, ite_true,
      List.length_cons] <;>
      first | obtain ⟨hc, s, hs, he⟩ := ih (p ++ [true]); exact ⟨by omega, true :: s, by simp [hs],
        by simp [he]⟩ | obtain ⟨hc, s, hs, he⟩ := ih (p ++ [false]); exact ⟨by omega, false :: s,
          by simp [hs], by simp [he]⟩

/-- **Allowed answers to a gapped density question.** At total search length `n`, a query
prefix `q` leaving `k<n` bits has yes floor `t k` and no ceiling `2*t(k+1)-t k` for its true
completion density. A yes answer must clear the floor; a no answer must stay below or at the
ceiling. In the overlap either answer is legal, with no monotonicity across prefixes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46, proposes a promise problem on prefixes. The two thresholds
and treatment of their endpoints are specified here. -/
def Admissible (n : ℕ) (f : List Bool → ℝ) (t : ℕ → ℝ) (O : ℕ → List Bool → Bool) : Prop :=
  ∀ k < n, ∀ q, q.length + k = n →
    (O k q = true → t k ≤ density f k q) ∧ (O k q = false → density f k q ≤ 2 * t (k + 1) - t k)

/-- **One-query witness invariant.** Start from prefix `p` with `k` bits left out of `n`. If
the true completion mean is at least `t k` and the density oracle is admissible, the score of
the returned word is at least `t 0`. In particular, a per-decision loss `t(k+1)-t k` suffices;
there is no promise that answers inside a gap are consistent between two related prefixes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46, asks for derandomized search. This finite invariant uses a
query about only the false child at each step. -/
theorem preserve {n : ℕ} {f : List Bool → ℝ} {t : ℕ → ℝ} {O : ℕ → List Bool → Bool}
    (ho : Admissible n f t O) (k : ℕ) (p : List Bool) (hp : p.length + k = n)
    (hd : t k ≤ density f k p) : t 0 ≤ f (walk O k p).1 := by
  induction k generalizing p with
  | zero => simpa [walk, density, Fintype.expect_const] using hd
  | succ k ih =>
    have hq := ho k (by omega) (p ++ [false]) (by simp; omega)
    rw [split] at hd
    cases h : O k (p ++ [false]) <;> simp only [walk, h, Bool.false_eq_true, ite_false, ite_true]
    · exact ih _ (by simp; omega) (by linarith [hq.2 h])
    · exact ih _ (by simp; omega) (hq.1 h)

/-- **A common additive-loss schedule.** For a search using `n` bits and `k` still free, use
$t_k=1/3+(k+1)/(9(n+1))$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46. The exercise does not specify these finite thresholds or
constants; they are chosen here for both verifier models. -/
noncomputable def floorAt (n k : ℕ) : ℝ := 1 / 3 + (k + 1 : ℝ) / (9 * (n + 1 : ℝ))

/-- **Root value of the schedule.** For every `n`, the schedule `floorAt n` at `k = n` free bits
equals $4/9$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46. The exercise does not specify this schedule; the value
is computed here. -/
theorem floorAt_self (n : ℕ) : floorAt n n = 4 / 9 := by
  unfold floorAt; field_simp; ring

/-- **Leaf value of the schedule.** For every `n`, including `n = 0`, the schedule `floorAt n` at
`k = 0` free bits is strictly greater than $1/3$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46. The exercise does not specify this schedule; the bound
is proved here. -/
theorem one_third_lt_floorAt_zero (n : ℕ) : (1 : ℝ) / 3 < floorAt n 0 := by
  unfold floorAt; push_cast; linarith [show (0 : ℝ) < 1 / (9 * (n + 1 : ℝ)) by positivity]

/-- **Deterministic verifier search.** At a fixed input let `A` convert search coins to candidate
witnesses in `Y`, and let `V` be a deterministic Boolean verifier. If at least two thirds of
uniform `n`-bit searches pass, the witness produced with the stated density oracle passes `V`.
This is a construction from the oracle, not an assumption that its output was already verified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2), p. 45, asks for a deterministic polynomial-time search if prBPP equals
prP. Here only the finite oracle reduction is proved. -/
theorem deterministic_witness {Y : Type*} (n : ℕ) (A : List Bool → Y) (V : Y → Bool)
    (O : ℕ → List Bool → Bool)
    (ho : Admissible n (fun w => if V (A w) then 1 else 0) (floorAt n) O)
    (h : 2 / 3 ≤ density (fun w => if V (A w) then 1 else 0) n []) :
    V (A (walk O n []).1) = true := by
  have hs := preserve ho n [] (by simp) (by rw [floorAt_self]; linarith)
  by_contra hn
  simp [hn] at hs
  linarith [one_third_lt_floorAt_zero n]

/-- **Randomized promise verifier search.** At a fixed input `A` produces a candidate using
`n` search bits. A fresh uniform `R`-coin verifier accepts yes witnesses with probability at
least $2/3$ and no witnesses with probability at most $1/3$. If `A` returns a yes witness with
probability at least $2/3$, fixing its coins using conditional verifier acceptance produces a
witness *outside the no-set*, not necessarily in the yes-set. No verdict is assumed in the gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(3), pp. 45–46, asks for non-membership in the no-set. The finite proof here
uses the $4/9$ root mean and the explicit positive margin at the leaf. -/
theorem promise_witness {Y R : Type*} [Fintype R] [Nonempty R] (n : ℕ) (A : List Bool → Y)
    (V : Y → R → Bool) (yes no : Set Y) [DecidablePred (· ∈ yes)]
    (O : ℕ → List Bool → Bool) :
    let v (y : Y) : ℝ := 𝔼 c, if V y c then (1 : ℝ) else 0
    (∀ y ∈ yes, 2 / 3 ≤ v y) → (∀ y ∈ no, v y ≤ 1 / 3) →
    2 / 3 ≤ density (fun w => if A w ∈ yes then 1 else 0) n [] →
    Admissible n (v ∘ A) (floorAt n) O → A (walk O n []).1 ∉ no := by
  intro v hy hn hs ho
  have hv (w : List Bool) : (if A w ∈ yes then (1 : ℝ) else 0) * (2 / 3) ≤ v (A w) := by
    split_ifs with hw
    · simpa using hy _ hw
    · simp only [zero_mul]; exact Finset.le_expect univ_nonempty fun _ _ => by split <;> norm_num
  have he := expect_le_expect (s := (univ : Finset (Fin n → Bool))) fun z _ => hv (List.ofFn z)
  have he' : density (fun w => if A w ∈ yes then 1 else 0) n [] * (2 / 3) ≤
      density (v ∘ A) n [] := by
    simpa only [density, List.nil_append, Function.comp_apply, expect_mul] using he
  have hf := preserve ho n [] (by simp) (by rw [floorAt_self]; linarith)
  change floorAt n 0 ≤ v (A (walk O n []).1) at hf
  intro hmem
  linarith [hn _ hmem, one_third_lt_floorAt_zero n]

/-- **Turning approximate densities into boolean answers.** At total search length `n`, let
`E k q` estimate the true density at `q` within $1/(9(n+1))$ when `k<n` bits remain. Comparing
against the parent floor, with ties accepted, gives admissible answers. Estimates need not be
monotone across prefixes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(2)–(3), pp. 45–46, asks about a promise decision reduction. The comparison
with this specific additive accuracy is proved here. -/
theorem approximate_oracle (n : ℕ) (f : List Bool → ℝ) (E : ℕ → List Bool → ℝ)
    (he : ∀ k < n, ∀ q : List Bool, q.length + k = n →
      |E k q - density f k q| ≤ 1 / (9 * (n + 1 : ℝ))) :
    Admissible n f (floorAt n) (fun k q => decide (floorAt n (k + 1) ≤ E k q)) := by
  intro k hk q hq
  obtain ⟨hl, hu⟩ := abs_le.mp (he k hk q hq)
  have step : floorAt n (k + 1) = floorAt n k + 1 / (9 * (n + 1 : ℝ)) := by
    unfold floorAt; push_cast; ring
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  constructor <;> intro h <;> linarith

/-- **A fresh verifier trial estimates a search-prefix density.** At prefix `p`, sample both a
uniform `k`-bit tail and a fresh uniform verifier coin in `R`, and observe the bit `V` on the
resulting candidate of `A`. Its mean is exactly the needed conditional acceptance, even when
several tails yield the same witness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.11(3), pp. 45–46, uses a probabilistic verifier. This finite sampling identity
supplies the bit used to estimate its conditional score here. -/
theorem joint_trial {Y R : Type*} [Fintype R] (A : List Bool → Y) (V : Y → R → Bool)
    (k : ℕ) (p : List Bool) :
    (𝔼 w : (Fin k → Bool) × R, if V (A (p ++ List.ofFn w.1)) w.2 then (1 : ℝ) else 0) =
      density (fun s => 𝔼 c, if V (A s) c then (1 : ℝ) else 0) k p := by
  rw [← univ_product_univ, expect_product]
  rfl

private theorem coord_mean {X : Type*} [Fintype X] [Nonempty X] {n : ℕ}
    (i : Fin n) (f : X → ℝ) : (𝔼 w : Fin n → X, f (w i)) = 𝔼 x, f x := by
  let E := Equiv.piSplitAt i fun _ => X
  rw [Fintype.expect_equiv E (fun w => f (w i)) (fun p => f p.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp

/-- **Finite sampling bound for a density query.** Let `a` be a Boolean experiment on one
uniform draw from a finite nonempty type `X`, for instance a search tail paired with a fresh
verifier coin. Run `N>0` independent trials. For any `η>0`, the fraction of rosters whose
success count differs from `N` times the one-trial mean by at least `Nη` is at most
$2\exp(-2N\eta^2)$. This is a per-query sampling bound, not a deterministic oracle or a
simultaneous guarantee across an adaptive run.

Source: W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified), specialised to indicator variables,
with a union bound for the two-sided form. -/
-- The bound is used for the sampling step of Vadhan, *Pseudorandomness*, §2.5,
-- Problem 2.11(2)–(3), pp. 45–46, which does not itself contain it. The proof instantiates the
-- repository's bounded-differences (McDiarmid) inequality `mcdiarmid_product_two_sided_general`.
theorem sampling_bound {X : Type*} [Fintype X] [Nonempty X] (a : X → Bool) (N : ℕ)
    (hN : 0 < N) (η : ℝ) (hη : 0 < η) :
    let f (x : X) : ℝ := if a x then 1 else 0
    let p := 𝔼 x, f x
    let count (w : Fin N → X) := ∑ j, f (w j)
    (#{w : Fin N → X | (N : ℝ) * η ≤ |count w - N * p|} : ℝ) / (Fintype.card X : ℝ) ^ N ≤
      2 * Real.exp (-2 * N * η ^ 2) := by
  intro f p count
  let mass : ℝ := 1 / Fintype.card X
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hn : ∑ _x : X, mass = 1 := by simp [mass, hcard.ne']
  have he : ∑ w : Fin N → X, (∏ _j : Fin N, mass) * count w = (N : ℝ) * p := calc
    _ = 𝔼 w, count w := by simp [expect, mass, NNRat.smul_def, ← mul_sum]
    _ = ∑ j : Fin N, 𝔼 w : Fin N → X, f (w j) := expect_sum_comm ..
    _ = _ := by simp [coord_mean, p]
  have hd (i : Fin N) (x y : Fin N → X) (h : ∀ j, j ≠ i → x j = y j) :
      |count x - count y| ≤ 1 := by
    have e : count x - count y = f (x i) - f (y i) := by
      simp only [count, ← sum_sub_distrib]
      exact sum_eq_single i (fun j _ hj => by rw [h j hj]; simp) (by simp)
    rw [e]; unfold f; split <;> split <;> norm_num
  have hmc := mcdiarmid_product_two_sided_general (α := fun _ : Fin N => X)
    (fun _ _ => mass) (fun _ _ => by positivity) (fun _ => hn) count (fun _ => 1)
    (fun _ => by norm_num) _ (mul_pos pos hη) hd
  rw [he] at hmc
  have ex : -2 * ((N : ℝ) * η) ^ 2 / N = -2 * N * η ^ 2 := by field_simp
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hmc
  rw [ex] at hmc
  simpa [mass, div_eq_mul_inv] using hmc

/-- **A per-question sample budget.** At search length `n`, take $N=243(n+1)^2$ independent
uniform samples of a Boolean experiment on finite nonempty `X`. Fewer than one third of rosters
have empirical success frequency differing from the true mean by at least the schedule's
half-width $1/(9(n+1))$ (stated as a count deviation).

Source: W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified), specialised to indicator variables,
with a union bound for the two-sided form, applied through `sampling_bound` with $N=243(n+1)^2$
and deviation $1/(9(n+1))$. -/
-- This budget serves the sampling step of Vadhan, *Pseudorandomness*, §2.5,
-- Problem 2.11(2)–(3), pp. 45–46.
theorem sampling_budget {X : Type*} [Fintype X] [Nonempty X] (a : X → Bool) (n : ℕ) :
    let N := 243 * (n + 1) ^ 2
    let f (x : X) : ℝ := if a x then 1 else 0
    let p := 𝔼 x, f x
    (#{w : Fin N → X | N * (1 / (9 * (n + 1 : ℝ))) ≤ |(∑ j, f (w j)) - N * p|} : ℝ) /
      (Fintype.card X : ℝ) ^ N < 1 / 3 := by
  intro N f p
  apply lt_of_le_of_lt (sampling_bound a N (by dsimp [N]; positivity) _ (by positivity))
  have e : -2 * (N : ℝ) * (1 / (9 * (n + 1 : ℝ))) ^ 2 = -6 := by
    dsimp [N]; push_cast; field_simp; ring
  rw [e, Real.exp_neg]
  have h := Real.add_one_le_exp (6 : ℝ)
  rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith

end PrefixWitnessDerandomization
