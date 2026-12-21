/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Error reduction by deterministic endpoint enumeration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124. The exercise asks for inverse-polynomial error with no extra bits. This
finite proof specifies the graph, contraction, deterministic path enumeration and query count; it
does not construct a uniformly efficient expander family.
-/

public section

namespace Complexity.FixedTape

open Finset MathlibExt.Combinatorics
variable {V L : Type*} (G : RotationMap V L)

/-- **Endpoint reached by a prescribed port word.**
Start at $x$ and follow each indicated port of the rotation map in chronological order.
At depth zero the unique empty word ends at $x$. The port sequence is data, not coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; this port traversal is part of the deterministic enumeration used here
to answer the question. -/
@[expose] def endpoint : (k : ℕ) → V → (Fin k → L) → V
  | 0, x, _ => x
  | k + 1, x, w => endpoint k (G.rot (x, w 0)).1 (Fin.tail w)

/-- **Transcript with all endpoint calls.**
For fixed input, $A$ maps its random tape to its Boolean answer. From starting tape $x$,
record one answer for every port word of length $k$, even if other words lead to the same
tape. The multiset records one call per entry rather than one per distinct endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the exercise specifies the randomness goal. This exhaustive transcript
is defined here, not sampled as a walk. -/
@[expose] def calls [Fintype L] (A : V → Bool) (k : ℕ) (x : V) : Multiset Bool :=
  univ.val.map (fun w ↦ A (endpoint G k x w))

/-- **Fixed-tape simulator.**
Return true if strictly more than half the endpoint answers are true. A tie returns false,
so an incorrect decision always requires at least half the calls to be incorrect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the exercise asks for error reduction without new bits. The
deterministic vote and its tie rule are specified here. -/
@[expose] def vote [Fintype L] (A : V → Bool) (k : ℕ) (x : V) : Bool :=
  let answers := calls G A k x
  decide (answers.card < 2 * answers.count true)

/-- **Exact number of calls.**
For a graph of degree $D$, the simulator makes $D^k$ endpoint runs at every starting tape.
At $k=0$ it runs the original algorithm once.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the exact enumeration cost is proved here and does not count
graph-navigation time. -/
theorem count_calls [Fintype L] (A : V → Bool) (k : ℕ) (x : V) :
    (calls G A k x).card = Fintype.card L ^ k := by simp [calls]

/-- **Endpoint average equals a power of the normalized walk.**
At each start, averaging a real score over all length-$k$ port words gives exactly the
$k$-fold transition average. In particular no injectivity of the endpoint map is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the matrix-power interpretation of this enumeration is proved here as
a step in the simulation. -/
theorem endpoint_average [Fintype L] (f : V → ℝ) (k : ℕ) (x : V) :
    univ.expect (fun w ↦ f (endpoint G k x w)) = (G.normalizedWalk^[k] f) x := by
  induction k generalizing x with
  | zero => simp [endpoint, expect_eq_sum_div_card]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) ↦ L)
    have eq := Equiv.sum_comp e (fun w ↦ f (endpoint G (k+1) x w))
    rw [Function.iterate_succ_apply', RotationMap.normalizedWalk, Fintype.expect_eq_sum_div_card,
      ← eq, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, endpoint, Fin.cons_zero, Fin.tail_cons]
    simp_rw [← ih, Fintype.expect_eq_sum_div_card]; rw [← sum_div]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ, Nat.cast_mul]; ring

private lemma variance_power [Fintype V] [Fintype L] [Nonempty L] {lam : ℝ}
    (hg : G.IsWalkBound lam) (g : V → ℝ) (hzero : univ.expect g = 0) (k : ℕ) :
    (univ.expect (G.normalizedWalk^[k] g) = 0) ∧
    univ.expect (fun x ↦ ((G.normalizedWalk^[k] g) x)^2) ≤
      lam^(2*k) * univ.expect (fun x ↦ (g x)^2) := by
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    rw [Function.iterate_succ_apply', G.expect_normalizedWalk]
    refine ⟨ih.1, (hg.2 _ ih.1).trans ?_⟩
    calc _ ≤ lam^2 * (lam^(2*k) * univ.expect (fun x ↦ g x ^ 2)) :=
            mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
      _ = _ := by rw [Nat.mul_succ, pow_add]; ring

/-- **Uniform fraction of tapes giving the wrong answer.**
For a fixed input with correct Boolean answer $b$, take the error indicator averaged over
the entire tape space. On bit words this is exactly the failure probability for uniform bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the exercise asks for BPP error reduction. Its one-input error is
measured here as a finite mean. -/
@[expose] noncomputable def error [Fintype V] (A : V → Bool) (b : Bool) : ℝ :=
  univ.expect (fun x ↦ if A x ≠ b then 1 else 0)

private lemma wrong [Fintype L] (A : V → Bool) (b : Bool) (k : ℕ) (x : V)
    (hw : vote G A k x ≠ b) : Fintype.card (Fin k → L) ≤
      2 * (univ.filter fun w ↦ A (endpoint G k x w) ≠ b).card := by
  let T := fun w ↦ A (endpoint G k x w) = true
  have cnt : (calls G A k x).count true = (univ.filter T).card := by
    simp only [calls, Multiset.count_map, card_def, filter_val, T, eq_comm (a := true)]
  have H := card_filter_add_card_filter_not (s := univ) T
  simp only [card_univ] at H
  change decide ((calls G A k x).card < 2 * (calls G A k x).count true) ≠ b at hw
  rw [count_calls, ← Fintype.card_pi_const L k, cnt] at hw
  cases b with
  | false =>
    have Hlt : Fintype.card (Fin k → L) < 2 * (univ.filter T).card := by simpa using hw
    simpa only [T, ne_eq, Bool.not_eq_false] using Hlt.le
  | true =>
    have HH : ¬ Fintype.card (Fin k → L) < 2 * (univ.filter T).card := by simpa using hw
    change Fintype.card (Fin k → L) ≤ 2 * (univ.filter fun w ↦ ¬T w).card; omega

/-- **Failures of the vote on a single uniform starting tape.**
Let $p<1/2$ be the initial failure fraction on a nonempty vertex set and let $λ$ bound the
normalized walk on centered scores. After enumerating length-$k$ paths from the sole random
start, the wrong-answer fraction is at most $λ^{2k}p(1-p)/(1/2-p)^2$. The graph has positive
degree, and both possible correct answers are covered, including ties resolved to false.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; this centered-variance inequality is proved here for a supplied
spectral walk, not stated by the exercise. -/
theorem vote_error [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] {lam : ℝ}
    (hg : G.IsWalkBound lam) (A : V → Bool) (b : Bool) (k : ℕ) (hp : error A b < 1 / 2) :
    error (vote G A k) b ≤ lam^(2*k) * error A b * (1-error A b) / (1/2-error A b)^2 := by
  let f (x : V) : ℝ := if A x ≠ b then 1 else 0
  let p := error A b; let g x := f x - p
  have hmean : univ.expect f = p := rfl
  have hz : univ.expect g = 0 := by rw [show g = (fun x ↦ f x - p) from rfl, expect_sub_distrib,
                                         hmean, expect_const univ_nonempty, sub_self]
  have hvar : univ.expect (fun x ↦ g x ^ 2) = p * (1-p) := by
    have sqb x : g x ^ 2 = f x * (1-2*p) + p^2 := by dsimp [g, f]; split_ifs <;> ring
    simp only [sqb, expect_add_distrib, ← expect_mul, expect_const univ_nonempty, hmean]; ring
  have bound := (variance_power G hg g hz k).2
  have pt (x : V) : (if vote G A k x ≠ b then (1:ℝ) else 0) * (1/2-p)^2 ≤
      ((G.normalizedWalk^[k] g) x)^2 := by
    split_ifs with h
    · have hc := wrong G A b k x h
      have hhalf : 1/2 ≤ univ.expect (fun w ↦ f (endpoint G k x w)) := by
        rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        simp only [f, sum_boole]; have H : (Fintype.card (Fin k → L) : ℝ) ≤ 2 *
            ((univ.filter fun w ↦ A (endpoint G k x w) ≠ b).card : ℝ) := by exact_mod_cast hc
        linarith
      rw [← endpoint_average]
      simp only [g, expect_sub_distrib, expect_const univ_nonempty, one_mul]
      apply pow_le_pow_left₀ (sub_nonneg.mpr hp.le); linarith
    · simp only [zero_mul]; positivity
  have H := expect_le_expect (s := univ) (fun x _ ↦ pt x)
  rw [← expect_mul] at H; rw [hvar] at bound
  rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hp))]
  exact H.trans (by simpa only [mul_assoc] using bound)

/-- **A fixed block length that halves the contraction factor.**
For $0\le λ<1$, take $h=\lceil1/(1-λ)\rceil$. Even the unsquared contraction after $h$
steps is at most $1/2$. This choice works for $λ=0$ and involves no logarithm of zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; the exercise asks for inverse-length error. This explicit
gap-dependent block length is a sufficient estimate proved here. -/
theorem half_block {lam : ℝ} (hl : lam ∈ Set.Ico 0 1) :
    lam ^ ⌈1 / (1 - lam)⌉₊ ≤ 1 / 2 := by
  let h := ⌈1 / (1 - lam)⌉₊
  have tang (k : ℕ) : lam ^ k * (1 + (k : ℝ) * (1 - lam)) ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left _ (pow_nonneg hl.1 _)) ih
      nlinarith only [mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (sq_nonneg (1-lam))]
  have hceil : 1 / (1 - lam) ≤ (h : ℝ) := Nat.le_ceil _
  have h1 := (div_le_iff₀ (sub_pos.mpr hl.2)).mp hceil
  have H : 2 ≤ 1 + (h : ℝ) * (1 - lam) := by linarith
  change lam ^ h ≤ 1 / 2
  linarith only [(mul_le_mul_of_nonneg_left H (pow_nonneg hl.1 h)).trans (tang h)]

private lemma ceiling_power (N : ℕ) (hn : 0 < N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  by_cases h : 1 < N
  · have ht := Nat.clog_pos (by decide : 1 < 2) h
    have hsmall := Nat.pow_pred_clog_lt_self 2 h
    have eq : (Nat.clog 2 N).pred + 1 = Nat.clog 2 N := Nat.succ_pred_eq_of_pos ht
    calc 2 ^ Nat.clog 2 N = 2 ^ (Nat.clog 2 N).pred * 2 := by
           rw [← pow_succ, eq]
         _ ≤ _ := by omega
  · have he : N = 1 := by omega
    simp [he]

/-- **Depth and polynomial call budget at inverse input length.**
Let $n>0$ be the input length and let $B>0$ bound the initial variance divided by the
squared voting margin. Let $0\le λ<1$ and put $h=\lceil1/(1-λ)\rceil$ and
$k=h\lceil\log_2(Bn)\rceil$: $h$ steps contract by at most $1/2$, and after $k$ steps
$λ^{2k}B\le1/n$. For every $D$, $D^k\le(2Bn)^{h\lceil\log_2 D\rceil}$.
For fixed degree $D$ and $h$, the corresponding number of calls is polynomial in $Bn$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; this numerical schedule and its polynomial call bound are derived
here, not supplied by the problem. -/
theorem schedule {lam : ℝ} (hl : lam ∈ Set.Ico 0 1) (n B D : ℕ) (hn : 0 < n) (hB : 0 < B) :
    let h := ⌈1 / (1 - lam)⌉₊
    let k := h * Nat.clog 2 (B*n)
    lam^(2*k) * B ≤ 1 / (n : ℝ) ∧ D^k ≤ (2*(B*n))^(h * Nat.clog 2 D) := by
  intro h k; let t := Nat.clog 2 (B*n)
  have split : lam^(2*k) = (lam^h)^(2*t) := by dsimp [k, t]; rw [← pow_mul]; ring_nf
  have hhalf : lam^(2*k) ≤ (1/2 : ℝ)^t := by
    rw [split]; apply (pow_le_pow_left₀ (pow_nonneg hl.1 h) (half_block hl) _).trans
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hmt : (B : ℝ) * n ≤ 2^t := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (B*n)
  constructor
  · apply (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg B)).trans
    rw [one_div, inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hn)]
    simpa using hmt
  · let e := Nat.clog 2 D
    calc D^k ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) D) _
      _ = (2^t)^(h*e) := by simp only [← pow_mul, k, t]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_left (ceiling_power _ (Nat.mul_pos hB hn)) _

/-- **Inverse-length error on the original random tape.**
For a fixed input of length $n>0$, the original computation reads one uniform $m$-bit tape.
Suppose its error is at most $1/2-η$ with $η>0$, and the supplied positive-degree rotation
map on those very tapes has centered contraction $λ<1$. Writing $B=\lceil1/(4η^2)\rceil$,
$h=\lceil1/(1-λ)\rceil$ and $k=h\lceil\log_2(Bn)\rceil$, the vote has error at most $1/n$.
The only random input remains that same $m$-bit word. For fixed positive margin, degree
and spectral gap the displayed endpoint-call budget is polynomial in $n$; the cost of
computing neighbors and the existence of suitable uniform families are not established here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.6, p. 124; it asks for a BPP simulation with exactly the original randomness.
This finite version assumes the graph and proves its error and call counts without a machine-time
conclusion. -/
theorem inverse_length {m n : ℕ} [Fintype L] [Nonempty L] (G : RotationMap (Fin m → Bool) L)
    {lam η : ℝ} (hG : G.IsWalkBound lam) (hl : lam < 1) (hη : 0 < η) (hn : 0 < n)
    (A : (Fin m → Bool) → Bool) (b : Bool) (herr : error A b ≤ 1 / 2 - η) :
    let B := ⌈1 / (4 * η ^ 2)⌉₊
    let h := ⌈1 / (1 - lam)⌉₊
    let k := h * Nat.clog 2 (B*n)
    error (vote G A k) b ≤ 1 / (n : ℝ) ∧ ∀ x,
      (calls G A k x).card = Fintype.card L ^ k ∧
      (calls G A k x).card ≤ (2*(B*n))^(h * Nat.clog 2 (Fintype.card L)) := by
  intro B h k; let p := error A b
  have hp : error A b < 1 / 2 := by linarith
  have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨hdec, hcalls⟩ := schedule ⟨hG.1, hl⟩ n B (Fintype.card L) hn hB
  refine ⟨(vote_error G hG A b k hp).trans (le_trans ?_ hdec), fun x ↦ ?_⟩
  · change lam^(2*k)*p*(1-p)/(1/2-p)^2 ≤ lam^(2*k)*B
    rw [mul_assoc, mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ (pow_nonneg hG.1 _)
    have hceil : 1 / (4 * η^2) ≤ (B : ℝ) := Nat.le_ceil _
    have h1 := (div_le_iff₀ (by positivity)).mp hceil
    have he : η ≤ 1/2-p := by dsimp [p]; linarith
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hp))]
    nlinarith only [h1, sq_nonneg (p-1/2),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le he 2) (Nat.cast_nonneg (α := ℝ) B)]
  · exact ⟨count_calls .., (count_calls ..).trans_le hcalls⟩

end Complexity.FixedTape
