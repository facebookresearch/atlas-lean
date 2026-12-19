/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.EnergyBased.RBM
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Previous-bit reconstruction for a permutation orbit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277. The exercise asks for cryptographic pseudorandomness of the
orbit output under a hardcore-predicate hypothesis. The finite loss and evaluation counts are
proved here for the specified classes, with a Boolean predicate and an explicit closure
assumption. No machine hardness is asserted.
-/

@[expose] public section
open Finset Function
open scoped BigOperators

namespace PermutationOrbitBits

variable {X : Type} {m : ℕ}

/-- **Forward orbit emission.** Starting at `x`, output `k` successive values of the Boolean
predicate `b`. Record in order exactly the states on which the transition `f` was called. The
last emitted bit needs no subsequent transition. This evaluator is also defined for nonbijective
maps; only the subsequent distribution argument requires a permutation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), p. 277, specifies the ordered predicate bits. The logged evaluator here
advances only when a further output is requested. -/
def emit (f : X → X) (b : X → Bool) : ℕ → X → List Bool × List X
  | 0, _ => ([], [])
  | 1, x => ([b x], [])
  | k + 2, x =>
    let t := emit f b (k + 1) (f x)
    (b x :: t.1, x :: t.2)

private theorem cons_emit (f : X → X) (b : X → Bool) (k : ℕ) (x : X) :
    (emit f b (k + 1) x).1 = b x :: (emit f b k (f x)).1 := by cases k <;> rfl

/-- **Order and exact call counts.** For any transition, state and `k`, the emitted word is
$(b(f^j(x)))_{0\le j<k}$ in increasing order, including the starting state. There are `k`
predicate outputs and `max(k−1,0)` transition calls in the trace, with repetitions counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), p. 277, asks about this orbit generator. These finite evaluator identities
and exact counts are verified here. -/
theorem emit_spec (f : X → X) (b : X → Bool) (k : ℕ) (x : X) :
    (emit f b k x).1 = List.ofFn (fun j : Fin k => b (f^[j.val] x)) ∧
    (emit f b k x).1.length = k ∧ (emit f b k x).2.length = k - 1 := by
  induction k generalizing x with
  | zero => simp [emit]
  | succ k ih =>
    obtain ⟨he, hl, ht⟩ := ih (f x)
    refine ⟨?_, ?_, ?_⟩
    · rw [cons_emit, he, List.ofFn_succ]; simp [iterate_succ_apply]
    · simp [cons_emit, hl]
    · cases k <;> simp_all [emit]

/-- **One-call previous-bit predictor.** Given only the successor state `y=f(x)`, generate a
genuine suffix of length `k` starting at `y`. Submit one word to `T`: a hardwired prefix, a
trial bit `t`, then that suffix. Output the trial on acceptance for positive orientation and
on rejection for negative orientation; otherwise complement it. The trace records submitted
words, predicate calls and forward transitions, in that order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), p. 277, suggests previous-bit prediction. The single-test rule and its
concrete accounting are constructed here. -/
def predict (f : X → X) (b : X → Bool) (T : List Bool → Bool) (pre : List Bool) (k : ℕ)
    (t s : Bool) (y : X) : Bool × List (List Bool) × ℕ × ℕ :=
  let suffix := emit f b k y
  let word := pre ++ t :: suffix.1
  (if T word = s then t else !t, [word], suffix.1.length, suffix.2.length)

/-- **Exact resources for the previous-bit experiment.** At a prefix of length `i` and suffix
of length `k`, the predictor submits one test word of length `i+1+k`, reads `k` predicate bits
and makes `max(k−1,0)` forward transition calls. Neither inversion nor computing `b(x)` given
`f(x)` is an operation used to assemble that word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), p. 277. The word and counts here concern the specific finite predictor,
not the exercise's polynomial-time conclusion. -/
theorem predict_trace (f : X → X) (b : X → Bool) (T : List Bool → Bool) (pre : List Bool)
    (k : ℕ) (t s : Bool) (y : X) : (predict f b T pre k t s y).2 =
      ([pre ++ t :: List.ofFn (fun j : Fin k => b (f^[j.val] y))], k, k - 1) := by
  simp only [predict, (emit_spec f b k y).1, List.length_ofFn, (emit_spec f b k y).2.2]

/-- **Acceptance indicator.** The real number $1$ for `true` and $0$ for `false`: an
abbreviation of `Cslib.MachineLearning.RBM.bit`. On uniform finite inputs and private coins,
the mean of this zero-one real value is the probability of acceptance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), p. 277, asks for indistinguishability. This indicator is the probability
convention in the finite statement. -/
abbrev val : Bool → ℝ := Cslib.MachineLearning.RBM.bit

/-- **Signed orbit-testing gap.** Subtract a test's acceptance probability on `m` uniform bits
from its acceptance probability on the ordered `m`-bit orbit of a uniform start. The test
receives only the word, not the start state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277, asks for a cryptographic generator. The signed finite gap at
a single length is used here. -/
noncomputable def gap [Fintype X] (f : X → X) (b : X → Bool) (m : ℕ) (T : List Bool → Bool) : ℝ :=
  (𝔼 x, val (T (emit f b m x).1)) - 𝔼 r : Fin m → Bool, val (T (List.ofFn r))

private noncomputable def H [Fintype X] (f : X → X) (b : X → Bool) (T : List Bool → Bool)
    (i k : ℕ) : ℝ := 𝔼 r : Fin i → Bool, 𝔼 x, val (T (List.ofFn r ++ (emit f b k x).1))

private theorem avgPair {i : ℕ} (F : (Fin (i + 1) → Bool) → ℝ) :
    (𝔼 r, F r) = 𝔼 r : Fin i → Bool, 𝔼 t : Bool, F (Fin.snoc r t) := by
  let E := (Equiv.prodComm (Fin i → Bool) Bool).trans (Fin.snocEquiv fun _ => Bool)
  rw [← Fintype.expect_equiv E (fun v => F (E v)) F (fun _ => rfl), ← univ_product_univ,
    expect_product]; rfl

private theorem coin (T : Bool → Bool) (b s : Bool) :
    (𝔼 t, val (decide ((if T t = s then t else !t) = b))) =
      1 / 2 + (if s then (1 : ℝ) else -1) * (val (T b) - 𝔼 t, val (T t)) := by
  simp only [expect, card_univ, Fintype.card_bool, Fintype.sum_bool]
  cases b <;> cases s <;> cases h : T false <;> cases g : T true <;>
    norm_num [val, Cslib.MachineLearning.RBM.bit, h, g, NNRat.smul_def]

private theorem fixed_edge [Fintype X] [Nonempty X] (f : Equiv.Perm X) (b : X → Bool)
    (T : List Bool → Bool) (i k : ℕ) :
    ∃ (s : Bool) (r : Fin i → Bool) (t : Bool),
      1 / 2 + |H f b T i (k + 1) - H f b T (i + 1) k| ≤
      𝔼 x, val (decide ((predict f b T (List.ofFn r) k t s (f x)).1 = b x)) := by
  let D (r : Fin i → Bool) (x : X) (t : Bool) := T (List.ofFn r ++ t :: (emit f b k (f x)).1)
  let Δ := H f b T i (k + 1) - H f b T (i + 1) k
  let s := decide (0 ≤ Δ)
  have realSide : H f b T i (k + 1) = 𝔼 r, 𝔼 x, val (D r x (b x)) := by simp [H, D, cons_emit]
  have randSide : H f b T (i + 1) k = 𝔼 r, 𝔼 x, 𝔼 t, val (D r x t) := by
    unfold H
    rw [avgPair]
    apply expect_congr rfl; intro r _
    rw [expect_comm univ univ (fun x t => val (D r x t))]
    apply expect_congr rfl; intro t _
    have he := Fintype.expect_equiv f (fun x => val (D r x t))
      (fun y => val (T (List.ofFn r ++ t :: (emit f b k y).1))) (fun _ => rfl)
    rw [List.ofFn_succ' (Fin.snoc r t)]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.append_assoc,
      List.singleton_append] using he.symm
  let W (r : Fin i → Bool) (x : X) (t : Bool) :=
    val (decide ((if D r x t = s then t else !t) = b x))
  have avg : (𝔼 r, 𝔼 x, 𝔼 t, W r x t) = 1 / 2 + |Δ| := by
    have sg : (if s then (1 : ℝ) else -1) * Δ = |Δ| := by
      by_cases h : 0 ≤ Δ
      · simp [s, h, abs_of_nonneg h]
      · simp [s, h, abs_of_neg (lt_of_not_ge h)]
    rw [← sg]; dsimp only [Δ]; rw [realSide, randSide]
    simp only [W, coin, expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sub_distrib]
  obtain ⟨r, _, hr⟩ := exists_le_of_le_expect univ_nonempty avg.ge
  rw [expect_comm] at hr
  obtain ⟨t, _, ht⟩ := exists_le_of_le_expect univ_nonempty hr
  exact ⟨s, r, t, ht⟩

private theorem walk_bound (v : ℕ → ℝ) (m : ℕ) (ε : ℝ)
    (h : ∀ i : Fin m, |v i.val - v (i.val + 1)| ≤ ε) : |v 0 - v m| ≤ m * ε := by
  have all (k : ℕ) (hk : k ≤ m) : |v 0 - v k| ≤ k * ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := h ⟨k, by omega⟩
      change |v k - v (k + 1)| ≤ ε at he
      have prev := ih (by omega)
      calc
        _ ≤ |v 0 - v k| + |v k - v (k + 1)| := abs_sub_le ..
        _ ≤ _ := by push_cast; linarith
  exact all m le_rfl

/-- **Hardwiring a previous-bit predictor.** For a permutation of a finite nonempty state set,
a Boolean predicate `b` and a test `T` on `m>0` bits, some pivot `i<m`, prefix of length `i`,
trial bit and orientation, all fixed before the input, give agreement at least one half plus
the absolute orbit gap divided by `m` when predicting `b(x)` from `f(x)` for uniform `x`.
The actual right suffix has `m-i-1` predicate bits. No earlier orbit bit is supplied to the
predictor: the prefix was independently randomized in the hybrid and then fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277, asks for a generator and hints at previous-bit
unpredictability. The finite loss, sign choice and hardwiring are proved here. -/
theorem reconstruct [Fintype X] [Nonempty X] (f : Equiv.Perm X) (b : X → Bool)
    (T : List Bool → Bool) (m : ℕ) (hm : 0 < m) :
    ∃ (i : Fin m) (s : Bool) (r : Fin i.val → Bool) (t : Bool),
      1 / 2 + |gap f b m T| / m ≤ 𝔼 x,
        val (decide ((predict f b T (List.ofFn r) (m - i.val - 1) t s (f x)).1 = b x)) := by
  let v (i : ℕ) := H f b T i (m - i)
  have hgap : gap f b m T = v 0 - v m := by simp [v, H, gap, emit]
  let E (i : Fin m) := |v i.val - v (i.val + 1)|
  obtain ⟨i, _, hi⟩ := exists_max_image univ E ⟨⟨0, hm⟩, mem_univ _⟩
  have hj := walk_bound v m (E i) (fun j => hi j (mem_univ _))
  have hdiv : |gap f b m T| / m ≤ E i := by
    rw [hgap, div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m), mul_comm]; exact hj
  obtain ⟨s, r, t, hr⟩ := fixed_edge f b T i.val (m - i.val - 1)
  refine ⟨i, s, r, t, le_trans (add_le_add (le_refl (1 / 2 : ℝ)) hdiv) ?_⟩
  have h₁ : m - i.val - 1 + 1 = m - i.val := by omega
  have h₂ : m - i.val - 1 = m - (i.val + 1) := by omega
  rw [h₁] at hr
  simpa only [E, v, h₂] using hr

/-- **Security from previous-bit hardness.** Suppose every predictor in `P` agrees with `b(x)`
from `f(x)` on at most `1/2+ε` of uniform states. For every allowed test `T`, assume `P` contains
the explicit one-call suffix predictors at all pivots with all hardwired prefixes, trial bits
and orientations. Then every such `T` has absolute gap at most `mε` on the `m`-bit orbit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277, asks for asymptotic pseudorandomness from a hardcore
predicate of a one-way permutation. This is a finite class-closure implication; it does not
assert existence of any one-way permutation or handle machine costs implicitly. -/
theorem security [Fintype X] [Nonempty X] (f : Equiv.Perm X) (b : X → Bool) (m : ℕ) (ε : ℝ)
    (P : Set (X → Bool)) (tests : Set (List Bool → Bool))
    (hard : ∀ A ∈ P, (𝔼 x, val (decide (A (f x) = b x))) ≤ 1 / 2 + ε)
    (closed : ∀ T ∈ tests, ∀ (i : Fin m) (r : Fin i.val → Bool) (t s : Bool),
      (fun y => (predict f b T (List.ofFn r) (m - i.val - 1) t s y).1) ∈ P)
    (T : List Bool → Bool) (hT : T ∈ tests) : |gap f b m T| ≤ m * ε := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gap, emit]
  obtain ⟨i, s, r, t, ha⟩ := reconstruct f b T m hm
  have hh := hard _ (closed T hT i r t s)
  have hd : |gap f b m T| / m ≤ ε := by linarith
  simpa [mul_comm] using (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp hd

/-- **Dropping orbit bits preserves the genuine suffix law.** For any test `T`, fix `r` arbitrary
prefix bits and drop `i` outputs of a uniformly started `i+k`-bit permutation orbit. The next
`k` bits have the same test acceptance as a fresh `k`-bit orbit appended to `r`. This does not
make those `k` bits independent. Bijectivity preserves the uniform *state* after `i` transitions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277, asks about a permutation and hints at previous-bit
prediction. This suffix-law identity makes the use of that hypothesis explicit. -/
theorem suffix_law [Fintype X] (f : Equiv.Perm X) (b : X → Bool) (T : List Bool → Bool)
    (r : List Bool) (i k : ℕ) :
    (𝔼 x, val (T (r ++ (emit f b (i + k) x).1.drop i))) =
      𝔼 y, val (T (r ++ (emit f b k y).1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hx (x : X) : (emit f b (i + 1 + k) x).1.drop (i + 1) =
        (emit f b (i + k) (f x)).1.drop i := by rw [Nat.succ_add, cons_emit]; rfl
    simp only [hx]
    exact (Fintype.expect_equiv f _ (fun y => val (T (r ++ (emit f b (i + k) y).1.drop i)))
      (fun _ => rfl)).trans ih

/-- **Private-coin orbit tests.** Run a test on the emitted word with an independent uniform
private coin from a finite nonempty set `C`. Assume hardness for the class `P` of previous-bit
predictors. If `P` contains the explicit single-query predictors obtained from each deterministic
coin restriction, the absolute difference between randomized-test acceptance on the orbit and
on a uniform word is at most `mε`. The test's coins are independent of the start and prefix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.13(2), pp. 276–277, asks for cryptographic security. This finite version averages
over private coins and states its nonuniform closure explicitly. -/
theorem randomized_security {C : Type} [Fintype C] [Nonempty C] [Fintype X] [Nonempty X]
    (f : Equiv.Perm X) (b : X → Bool) (m : ℕ) (ε : ℝ) (P : Set (X → Bool))
    (hard : ∀ A ∈ P, (𝔼 x, val (decide (A (f x) = b x))) ≤ 1 / 2 + ε)
    (T : C → List Bool → Bool) (closed : ∀ c (i : Fin m) (r : Fin i.val → Bool) (t s : Bool),
      (fun y => (predict f b (T c) (List.ofFn r) (m - i.val - 1) t s y).1) ∈ P) :
    |(𝔼 x, 𝔼 c, val (T c (emit f b m x).1)) -
      (𝔼 r : Fin m → Bool, 𝔼 c, val (T c (List.ofFn r)))| ≤ m * ε := by
  have hs (c : C) : |gap f b m (T c)| ≤ m * ε :=
    security f b m ε P (Set.range T) hard (fun _ ⟨a, ha⟩ => ha ▸ closed a) _ ⟨c, rfl⟩
  rw [expect_comm univ univ (fun x c => val (T c (emit f b m x).1)),
    expect_comm univ univ (fun r c => val (T c (List.ofFn r))), ← expect_sub_distrib]
  exact (abs_expect_le univ (fun c => gap f b m (T c))).trans
    (expect_le univ_nonempty fun c _ => hs c)

end PermutationOrbitBits
