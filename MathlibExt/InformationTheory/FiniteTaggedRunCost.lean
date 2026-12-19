/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace InformationTheory

/-- Count new chunks of `b` opened while reading the word, with cap `k + 1`.
The last argument counts consecutive copies of `b` immediately before the word.
An opposite bit resets that count. -/
private def chunksFrom (k : ℕ) (b : Bool) : List Bool → ℕ → ℕ
  | [], _ => 0
  | x :: xs, r =>
    if x = b then
      (if k + 1 ∣ r then 1 else 0) + chunksFrom k b xs (r + 1)
    else
      chunksFrom k b xs 0

noncomputable section

/-- Finite sum for the contribution of a single symbol of mass `a`, with cap `k + 1`
and word length `n`. The index `i` counts preceding bits in the same run. -/
private def symbolCost (k n : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range n, if k + 1 ∣ i then
    a ^ (i + 1) * (1 + ((n : ℝ) - 1 - i) * (1 - a)) else 0

private def chance (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def weight {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, chance p (x i)

private def mean (p : ℝ) (n : ℕ) (f : List Bool → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, weight p x * f (List.ofFn x)

private lemma totalWeight (p : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, weight p x = 1 := by
  classical
  have hb : ∑ b : Bool, chance p b = 1 := by
    rw [Fintype.sum_bool]
    simp [chance]
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => chance p b)]
  simp only [hb, Finset.prod_const_one]

private lemma weightCons {n : ℕ} (p : ℝ) (b : Bool) (x : Fin n → Bool) :
    weight p (Fin.cons b x) = chance p b * weight p x := by
  simp [weight, Fin.prod_univ_succ]

private lemma splitMean (p : ℝ) (n : ℕ) (f : List Bool → ℝ) :
    mean p (n + 1) f =
      (1 - p) * mean p n (fun w => f (false :: w)) +
      p * mean p n (fun w => f (true :: w)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    mean p (n + 1) f =
        ∑ t : Bool × (Fin n → Bool), weight p (e t) * f (List.ofFn (e t)) :=
      (e.sum_comp (fun x => weight p x * f (List.ofFn x))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Fin.consEquiv_apply, weightCons, List.ofFn_cons, mean,
        chance, Bool.false_eq_true, ↓reduceIte, mul_assoc, Finset.mul_sum]; ring

private lemma shiftMean (p : ℝ) (n : ℕ) (s : ℝ) (f : List Bool → ℝ) :
    mean p n (fun w => s + f w) = s + mean p n f := by
  simp only [mean, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, totalWeight, one_mul]

private def mark (k i : ℕ) : ℝ := if k + 1 ∣ i then 1 else 0

-- Contributions before the first reset, taking the incoming run length into account.
private def initial (k n r : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range n, a ^ (i + 1) * mark k (r + i)

-- Contributions of runs starting strictly inside the word.
private def internalCost (k n : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range n, ((n : ℝ) - 1 - i) * (1 - a) * (a ^ (i + 1) * mark k i)

private lemma initialSucc (k n r : ℕ) (a : ℝ) :
    initial k (n + 1) r a = a * (mark k r + initial k n (r + 1) a) := by
  calc
    _ = (∑ i ∈ range n, a ^ ((i + 1) + 1) * mark k (r + (i + 1))) +
        a * mark k r := by
      rw [initial, Finset.sum_range_succ']; simp
    _ = (∑ i ∈ range n, a * (a ^ (i + 1) * mark k ((r + 1) + i))) +
        a * mark k r := by
      apply congrArg (· + a * mark k r)
      apply Finset.sum_congr rfl
      intro i _
      rw [show r + (i + 1) = (r + 1) + i by omega, pow_succ a (i + 1)]; ring
    _ = _ := by rw [initial, mul_add, Finset.mul_sum]; ring

private lemma internalSucc (k n : ℕ) (a : ℝ) :
    internalCost k (n + 1) a = internalCost k n a + (1 - a) * initial k n 0 a := by
  unfold internalCost
  rw [Finset.sum_range_succ]
  have hz : (n : ℝ) + 1 - 1 - n = 0 := by ring
  simp only [Nat.cast_succ, hz, zero_mul, add_zero, initial, Nat.zero_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma chunkStep (k n r : ℕ) (p : ℝ) (b : Bool) :
    mean p (n + 1) (fun w => (chunksFrom k b w r : ℝ)) =
      (1 - chance p b) * mean p n (fun w => (chunksFrom k b w 0 : ℝ)) +
      chance p b * (mark k r + mean p n (fun w => (chunksFrom k b w (r + 1) : ℝ))) := by
  rw [splitMean]
  cases b <;> by_cases h : k + 1 ∣ r <;>
    simp [chunksFrom, h, mark, chance, Nat.cast_add, shiftMean] <;> ring

private lemma meanFrom (k n r : ℕ) (p : ℝ) (b : Bool) :
    mean p n (fun w => (chunksFrom k b w r : ℝ)) =
      initial k n r (chance p b) + internalCost k n (chance p b) := by
  induction n generalizing r with
  | zero => simp [mean, chunksFrom, initial, internalCost]
  | succ n ih =>
    rw [chunkStep, ih 0, ih (r + 1), initialSucc, internalSucc]
    ring

private lemma freshCost (k n : ℕ) (a : ℝ) :
    initial k n 0 a + internalCost k n a = symbolCost k n a := by
  simp only [initial, internalCost, symbolCost, Nat.zero_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : k + 1 ∣ i <;> simp [mark, h]; ring

-- Source context: for cap 255 the exercise stores each chunk in nine bits; that format is not
-- formalized here.
/-- **Exact expected size of a capped run code.**
For a word over $\{0,1\}$, split every maximal constant run into consecutive chunks of exactly
`k + 1` bits, except that the last chunk of a run may be shorter; no chunk is empty. Thus a run
of length $\ell\ge1$ gives $\lceil \ell/(k+1)\rceil$ chunks, and chunks of both symbols are
counted. For every real `p` and every length `n`, summing this chunk count over all words
$x$ of length `n` with weight $\prod_i w(x_i)$, where $w(1)=p$ and $w(0)=1-p$, gives
$C(p)+C(1-p)$, where $C(a)$ is the sum, over the multiples $i<n$ of `k + 1`, of
$a^{i+1}(1+(n-1-i)(1-a))$. Both terms are present even when $p=1-p$. For $p\in[0,1]$ the
left side is the expected number of chunks of an iid Bernoulli($p$) word of length `n`.
Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.6, p. 266, asks for a limiting mean rate with cap 255
and one-probability 1/128. This formalization derives the exact finite-block expectation for
arbitrary positive cap, including contributions from both ends of the word.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_tagged_run_cost (k n : ℕ) (p : ℝ) :
    let count := fun (k : ℕ) (b : Bool) (w : List Bool) =>
      w.foldr (fun x g r => if x = b then (if k + 1 ∣ r then 1 else 0) + g (r + 1)
        else g 0) (fun _ : ℕ => (0 : ℕ))
    let cost := fun (k n : ℕ) (a : ℝ) => ∑ i ∈ range n, if k + 1 ∣ i then
      a ^ (i + 1) * (1 + ((n : ℝ) - 1 - i) * (1 - a)) else 0
    (∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) *
      ((count k true (List.ofFn x) 0 : ℝ) +
       (count k false (List.ofFn x) 0 : ℝ))) =
      cost k n p + cost k n (1 - p) := by
  intro count cost
  have eval (b : Bool) (w : List Bool) (r : ℕ) : count k b w r = chunksFrom k b w r := by
    induction w generalizing r with
    | nil => rfl
    | cons x xs ih => by_cases h : x = b <;> simp [count,chunksFrom,h,ih]
  simp_rw [eval]
  change _ = symbolCost k n p + symbolCost k n (1 - p)
  have one (b : Bool) :
      mean p n (fun w => (chunksFrom k b w 0 : ℝ)) = symbolCost k n (chance p b) :=
    (meanFrom k n 0 p b).trans (freshCost k n (chance p b))
  simp only [mul_add, Finset.sum_add_distrib]
  change mean p n (fun w => (chunksFrom k true w 0 : ℝ)) +
      mean p n (fun w => (chunksFrom k false w 0 : ℝ)) = _
  rw [one true, one false]; rfl

end

end InformationTheory
