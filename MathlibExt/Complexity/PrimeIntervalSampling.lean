/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeNumberTheorem
public import Mathlib.Data.Nat.Size
public import MathlibExt.Probability.HoeffdingBernoulliSumAbsTail
import Mathlib.Tactic

/-!
# Verified prime search with a bounded supply of random bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
Problem 2.4, p. 41. The exercise asks for eventual deterministic polynomial-time prime generation
under a complexity-class collapse. The finite sampler and tolerant oracle comparison contract are
proved here with concrete budgets; the contract does not itself implement the required oracle in
polynomial time. -/

public section

namespace Complexity.PrimeInterval

open Filter Finset Asymptotics
open scoped Topology

/-- **Count the prime offsets.**
There are exactly $N$ offsets, from zero up to but excluding $N$. Count offsets $r$ for
which $N+r$ is prime. Thus the left endpoint participates, unlike in a difference of two
inclusive counting functions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; this count implements the half-open interval requested there. -/
@[expose] def count (N : ℕ) := Nat.count (fun r ↦ (N + r).Prime) N

/-- **Half-open prime-counting identity.**
Adding the number of primes strictly below $N$ to the number of good offsets gives the
number strictly below $2N$. This identity has no large-input exception.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; this boundary identity is used here to apply the usual inclusive prime number theorem. -/
theorem count_eq (N : ℕ) : (2 * N).primeCounting' = N.primeCounting' + count N := by
  rw [two_mul]; exact Nat.count_add _ _ _

private lemma pnt_window : ∀ᶠ N : ℕ in atTop,
    7 / 8 * N ≤ (N.primeCounting : ℝ) * Real.log N ∧
      (N.primeCounting : ℝ) * Real.log N ≤ 9 / 8 * N := by
  have nz : ∀ᶠ N : ℕ in atTop, (N : ℝ) / Real.log N ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_ne_zero (by linarith) (Real.log_pos h).ne'
  have H := (isEquivalent_iff_tendsto_one nz).mp
    MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem
  filter_upwards [H.eventually_const_le (by norm_num : (7 / 8 : ℝ) < 1),
    H.eventually_le_const (by norm_num : (1 : ℝ) < 9 / 8), eventually_ge_atTop 2] with n hlo hhi hn
  change 7 / 8 ≤ (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) at hlo
  change (n.primeCounting : ℝ) / ((n : ℝ) / Real.log n) ≤ 9 / 8 at hhi
  have h : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [div_div_eq_mul_div, le_div_iff₀ (by linarith)] at hlo
  rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)] at hhi
  exact ⟨hlo, hhi⟩

/-- **Eventual supply of primes in the interval.**
For all sufficiently large $N$, the half-open interval contains at least $N/(4\ln N)$
primes. The bound comes from the prime number theorem at both $N$ and $2N$; it does not
assume a short-interval prime estimate or provide a numerical starting point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; the problem asks to use the prime number theorem. The finite constant and half-open transfer are derived here. -/
theorem density : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ 4 * count N * Real.log N := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 pnt_window
  filter_upwards [eventually_ge_atTop (max a 16)] with n hn
  have hsmall := ha n (by omega); have hlarge := ha (2 * n) (by omega)
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
  have hlog := Real.log_le_log (by norm_num) h16
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hlog
  have hn0 : (0 : ℝ) < n := by linarith
  have hd := hlarge.1; rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn0.ne'] at hd
  have hnot : ¬(2 * n).Prime := by rw [Nat.prime_mul_iff]; omega
  have hc := count_eq n
  have hcount : (2 * n).primeCounting ≤ n.primeCounting + count n := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hnot, ite_false,
      add_zero] at *
    split_ifs <;> omega
  have hh : ((2 * n).primeCounting : ℝ) * Real.log n ≤
      ((n.primeCounting : ℝ) + count n) * Real.log n := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith)); exact_mod_cast hcount
  norm_num at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) (2 * n).primeCounting)
  have lead : 7 * (n : ℝ) ≤ 5 * ((2 * n).primeCounting : ℝ) * Real.log n := by
    linarith only [show 7 / 4 * (n : ℝ) ≤ ((2 * n).primeCounting : ℝ) * Real.log 2 +
        ((2 * n).primeCounting : ℝ) * Real.log n by linarith only [hd], hmul]
  linarith only [lead, hsmall.2, hh, hn0]


/-- **A bounded first-prime search.**
Read the offsets in order. Out-of-range draws consume a trial but never cause an output;
for an in-range draw decide primality exactly. Return the first verified prime, or none,
and the number of inspected draws. No primality-testing time bound is implicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
the exercise mentions a randomized primality test. This bounded sampler instead specifies exact
verification and counts inspections. -/
@[expose] def search (N : ℕ) : List ℕ → Option ℕ × ℕ
  | [] => (none, 0)
  | r :: rs => if r < N ∧ (N + r).Prime then (some (N + r), 1) else
      let z := search N rs; (z.1, z.2 + 1)

/-- **Soundness, exhaustion and inspection budget.**
On any list, the sampler fails exactly when no offset is valid. A returned value really
is prime in the half-open interval, and the number of inspections is at most the list length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; these guarantees reflect the bounded implementation here, not a worst-case runtime theorem. -/
theorem verified (N : ℕ) (rs : List ℕ) : (search N rs).2 ≤ rs.length ∧
    ((search N rs).1 = none ↔ ∀ r ∈ rs, ¬ (r < N ∧ (N + r).Prime)) ∧
    ∀ p, (search N rs).1 = some p → N ≤ p ∧ p < 2 * N ∧ p.Prime := by
  induction rs with
  | nil => simp [search]
  | cons r rs ih =>
    by_cases h : r < N ∧ (N + r).Prime
    · simp [search, h]; omega
    · simp only [search, ite_eq_right h, List.length_cons, Nat.add_le_add_iff_right,
        List.forall_mem_cons,
        show (¬ (r < N ∧ (N + r).Prime)) = True from propext (iff_true_intro h),
        true_and]; exact ih

private abbrev bad (N Q : ℕ) := univ.filter (fun i : Fin Q ↦ ¬ (i.val < N ∧ (N + i.val).Prime))
private lemma bad_card {N Q : ℕ} (hq : N ≤ Q) : (bad N Q).card = Q - count N := by
  have good : (univ.filter (fun i : Fin Q ↦ i.val < N ∧ (N + i.val).Prime)).card = count N := by
    rw [count, Nat.count_eq_card_filter_range]; apply card_nbij Fin.val
    · intro i hi; simpa using hi
    · exact Fin.val_injective.injOn
    · intro r hr; obtain ⟨h1, h2⟩ := (show r < N ∧ (N + r).Prime by simpa using hr)
      exact ⟨⟨r, h1.trans_le hq⟩, by simp [h1, h2], rfl⟩
  have H := card_filter_add_card_filter_not (s := univ)
    (fun i : Fin Q ↦ i.val < N ∧ (N + i.val).Prime)
  rw [good, card_univ, Fintype.card_fin] at H; unfold bad; omega

/-- **Exact failure probability with rejection, not modular reduction.**
For $Q\ge N$ and $Q>0$, feed the sampler $t$ independent uniform draws from $[0,Q)$.
The failing fraction is $((Q-K)/Q)^t$, where $K$ is the interval prime count. Taking $Q=N$
gives uniform offsets; taking a power of two gives an exact fixed-bit implementation that
charges all rejected draws, even when $N$ is not a power of two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46; the exercise does not give this exact finite error or sampling convention. -/
theorem failure {N Q : ℕ} (hq : N ≤ Q) (hQ : 0 < Q) (t : ℕ) :
    ((univ.filter fun w : Fin t → Fin Q ↦
      (search N (List.ofFn fun j ↦ (w j).val)).1 = none).card : ℝ) /
      Fintype.card (Fin t → Fin Q) = (1 - count N / (Q : ℝ)) ^ t := by
  have eq : (univ.filter fun w : Fin t → Fin Q ↦
      (search N (List.ofFn fun j ↦ (w j).val)).1 = none) =
      Fintype.piFinset (fun _ : Fin t ↦ bad N Q) := by
    ext w; simp only [mem_filter, mem_univ, true_and, (verified ..).2.1, Fintype.mem_piFinset]
    simp
  rw [eq, Fintype.card_piFinset]; simp only [bad_card hq, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, ← div_pow]
  have hk : count N ≤ Q := (Nat.count_le ..).trans hq
  rw [Nat.cast_sub hk]; congr 1; field_simp

private lemma bit_density : ∀ᶠ N : ℕ in atTop,
    (2 ^ N.size : ℝ) ≤ 8 * count N * N.size := by
  filter_upwards [density, eventually_ge_atTop 2] with N h hn
  have hs := Nat.size_pos.mpr (by omega : 0 < N)
  have hQ : 2 ^ N.size ≤ 2 * N := by
    rw [← Nat.pow_pred_mul hs]; have H := (Nat.lt_size (m := N.size - 1) (n := N)).mp (by omega)
    omega
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N)
    (by exact_mod_cast (Nat.lt_size_self N).le : (N : ℝ) ≤ 2 ^ N.size)
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl : Real.log N ≤ N.size := hlog.trans (by
    simpa using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) N.size))
  have hR : (2 : ℝ) ^ N.size ≤ 2 * N := by exact_mod_cast hQ
  linarith only [hR, h, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (count N))]

private lemma survival (p : ℝ) (hp : p ∈ Set.Icc 0 1) (t : ℕ) :
    (1 - p) ^ t * (1 + t * p) ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hp.2) _)) ih
    nlinarith only [mul_nonneg (show 0 ≤ (t : ℝ) + 1 by positivity) (sq_nonneg p)]

/-- **A linear-in-bit-length number of trials suffices.**
Let $b$ be the binary length of $N$. For all sufficiently large inputs, $16b$ trials on
independent $b$-bit words fail with probability at most $1/3$. There are $16b^2$ fair bits
in the whole tape. Each trial inspects at most one candidate; there is no unbounded loop.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
the sample and tape lengths and their error guarantee are finite consequences proved here,
independent of derandomization. -/
theorem bounded : ∀ᶠ N : ℕ in atTop, let b := N.size; let Q := 2 ^ b; let t := 16 * b
    ((univ.filter fun w : Fin t → Fin Q ↦
      (search N (List.ofFn fun j ↦ (w j).val)).1 = none).card : ℝ) /
      Fintype.card (Fin t → Fin Q) ≤ 1 / 3 ∧
        Nonempty ((Fin (16 * b ^ 2) → Bool) ≃ (Fin t → Fin Q)) := by
  filter_upwards [bit_density] with N h; intro b Q t
  have hQ : 0 < Q := Nat.two_pow_pos _
  have hQN : N ≤ Q := (Nat.lt_size_self N).le
  let p := count N / (Q : ℝ)
  have hp : p ∈ Set.Icc 0 1 := ⟨by dsimp [p]; positivity,
    (div_le_one (Nat.cast_pos.mpr hQ)).mpr (by exact_mod_cast (Nat.count_le ..).trans hQN)⟩
  have hz : (Q : ℝ) ≤ 8 * count N * b := by simpa only [Q, Nat.cast_pow, Nat.cast_ofNat] using h
  have hk : 2 ≤ (t : ℝ) * p := by
    dsimp [p, t]; push_cast; rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hQ)]; linarith
  constructor
  · rw [failure hQN hQ]; change (1 - p) ^ t ≤ 1 / 3
    nlinarith only [survival p hp t,
      mul_nonneg (pow_nonneg (sub_nonneg.mpr hp.2) t) (sub_nonneg.mpr hk)]
  · refine ⟨Fintype.equivOfCardEq ?_⟩
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Q, t, ← pow_mul]; ring_nf

/-- **Mean acceptance on a dyadic block of offsets.**
For a verifier acceptance function $A$, this is its average over $2^k$ consecutive offsets
starting at $a$. These are mathematical promise parameters; the selector is not given an
oracle for computing exact means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(2)–(4), pp. 45–46;
the prefix hint is for Part (2). This construction instead compares adjacent halves of a padded
offset interval. -/
@[expose] noncomputable def mean (A : ℕ → ℝ) (a k : ℕ) : ℝ :=
  (∑ i ∈ range (2 ^ k), A (a + i)) / 2 ^ k

private lemma halves (A : ℕ → ℝ) (a k : ℕ) :
    2 * mean A a (k + 1) = mean A a k + mean A (a + 2 ^ k) k := by
  simp only [mean, pow_succ, Nat.mul_two, sum_range_add, Nat.add_assoc, add_div]; ring

/-- **Descent using binary decisions.**
Starting from $[a,a+2^k)$, the decision on $(a,k-1)$ selects the left half on false and
the right half on true. The algorithm performs one decision per level and outputs the
sole remaining offset. Neither scoring nor sampling is performed inside this recursion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
the exercise requests conditional deterministic search. This particular finite decision-to-search
procedure is defined here. -/
@[expose] def descend (choose : ℕ → ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => descend choose (if choose a k then a + 2 ^ k else a) k

/-- **A tolerant comparison contract suffices for finding a prime.**
Let $b$ be the input length. The verifier accepts valid prime offsets with probability at
least $1/2$ and accepts invalid offsets (including padding) with probability at most
$1/(64b)$. A deterministic comparison may choose either child unless their acceptance
means differ by more than $1/(32b^2)$, when it must choose the larger. For all large $N$,
$b$ such decisions return an actual prime in the required interval. A gap decision must
be correct on its promise; per-call randomized success alone does not meet this contract.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(3)–(4), p. 46;
it asks for the consequence under prBPP = prP using randomized primality. This is a conditional
finite selector with explicit verifier errors and comparison tolerances, not a proof of the class
equality. -/
theorem selection : ∀ᶠ N : ℕ in atTop, let b := N.size
    let δ := 1 / (32 * (b : ℝ) ^ 2)
    ∀ (A : ℕ → ℝ) (choose : ℕ → ℕ → Bool), (∀ r, 0 ≤ A r) →
    (∀ r, r < N ∧ (N + r).Prime → 1 / 2 ≤ A r) →
    (∀ r, ¬ (r < N ∧ (N + r).Prime) → A r ≤ 1 / (64 * b)) →
    (∀ a k, a + 2 ^ (k + 1) ≤ 2 ^ b →
      (mean A a k + δ < mean A (a + 2 ^ k) k → choose a k = true) ∧
      (mean A (a + 2 ^ k) k + δ < mean A a k → choose a k = false)) →
    let p := N + descend choose 0 b
    N ≤ p ∧ p < 2 * N ∧ p.Prime := by
  filter_upwards [bit_density, eventually_ge_atTop 2] with N h hn
  intro b δ A choose hpos good bad' cmp
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.size_pos.mpr (by omega : 0 < N)
  have root : 1 / (16 * b) ≤ mean A 0 b := by
    have hsum : (∑ r ∈ range N, if (N + r).Prime then (1 / 2 : ℝ) else 0) ≤ ∑ r ∈ range N, A r := by
      apply sum_le_sum; intro r hr; split_ifs with H
      · exact good _ ⟨mem_range.mp hr, H⟩
      · exact hpos _
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      ← Nat.count_eq_card_filter_range] at hsum
    change count N * (1 / 2 : ℝ) ≤ _ at hsum
    have hlong := sum_le_sum_of_subset_of_nonneg (s := range N) (t := range (2 ^ b))
      (range_mono (Nat.lt_size_self N).le) (fun i _ _ ↦ hpos i)
    rw [mean]; simp only [zero_add]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change (2 : ℝ) ^ b ≤ 8 * count N * b at h
    nlinarith only [h, mul_le_mul_of_nonneg_right (hsum.trans hlong) hb.le]
  have step (k a : ℕ) (ha : a + 2 ^ k ≤ 2 ^ b) : mean A a k - k * δ ≤ A (descend choose a k) := by
    induction k generalizing a with
    | zero => simp [mean, descend]
    | succ k ih =>
      have hc := cmp a k ha; have hsplit := halves A a k
      rw [pow_succ] at ha; simp only [descend, Nat.cast_succ]
      have hδ : 0 ≤ δ := by dsimp [δ]; positivity
      cases hq : choose a k
      · simp [hq] at hc; simp only [Bool.false_eq_true, ite_false]
        linarith only [hc, hsplit, hδ, ih a (by omega)]
      · simp [hq] at hc; simp only [ite_true]
        linarith only [hc, hsplit, hδ, ih (a + 2 ^ k) (by omega)]
  let r := descend choose 0 b
  have lower := step b 0 (by simp)
  have margin : 1 / (64 * b) < 1 / (16 * b) - b * δ := by dsimp only [δ]; field_simp; nlinarith
  have valid : r < N ∧ (N + r).Prime := by
    by_contra hno; have hh := bad' r hno; change _ ≤ A r at lower; linarith
  exact ⟨by omega, by omega, valid.2⟩

open MeasureTheory ProbabilityTheory

/-- **One randomized decision trial for comparing the two halves.**
Flip a fair coin: on the right half report the verifier's answer, on the left report its
complement. Sample a uniform offset in the selected half. The trial's mean differs from
$1/2$ by exactly half the difference between the two verifier means, including errors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(3)–(4), p. 46;
this comparison trial is a local way to implement the promised decision, not an assumption that
empirical estimates are exact. -/
theorem trial_mean (A : ℕ → ℝ) (a k : ℕ) :
    (mean (fun r ↦ 1 - A r) a k + mean A (a + 2 ^ k) k) / 2 - 1 / 2 =
      (mean A (a + 2 ^ k) k - mean A a k) / 2 := by
  simp only [mean, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_ofNat]; field_simp; ring

/-- **Finite majority budget for a noisy verifier or comparison.**
Take $t>0$ independent binary trials of common mean $p$ separated from $1/2$ by more than
$γ>0$. Strict majority (ties false) gives the wrong sign with probability at most
$2/(1+2tγ^2)$. Thus a comparison gap larger than $δ$ permits $γ=δ/2$ and $t\ge10/δ^2$
for error at most $1/3$. A $1/3$-error primality verifier permits $γ=1/8$ and $t=4096b$
for error at most $1/(64b)$ when $b>0$. These are trial counts, not machine-time bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
the task invokes BPP primality testing. This bound accounts for both false positives and false
negatives under independent repetitions. -/
theorem majority {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} (ht : 0 < t) (X : Fin t → Ω → ℝ) (p γ : ℝ) (hi : iIndepFun X μ)
    (hm : ∀ j, AEMeasurable (X j) μ) (h01 : ∀ j, ∀ᵐ w ∂μ, X j w = 0 ∨ X j w = 1)
    (hμ : ∀ j, ∫ w, X j w ∂μ = p) (hγ : 0 < γ) (hg : γ < |p - 1 / 2|) :
    μ.real {w | ¬ (1 / 2 < p ↔ (t : ℝ) / 2 < ∑ j, X j w)} ≤ 2 / (1 + 2 * t * γ ^ 2) := by
  have H := hoeffding_bernoulli_sum_abs_tail X p γ hi hm h01 hμ hγ
  apply (measureReal_mono (s₂ := {w | γ * t < |(∑ j, X j w) - t * p|})
    ?_ (measure_ne_top μ _)).trans (H.trans ?_)
  · intro w hw; change ¬ (_ ↔ _) at hw; change _ < |_ - _|
    rcases lt_or_ge (1 / 2 : ℝ) p with hp | hp
    · have h := not_lt.mp (fun h ↦ hw ⟨fun _ ↦ h, fun _ ↦ hp⟩)
      rw [abs_of_pos (sub_pos.mpr hp)] at hg; apply lt_of_lt_of_le _ (neg_le_abs _)
      nlinarith only [h, mul_lt_mul_of_pos_left hg (Nat.cast_pos.mpr ht)]
    · have h := not_le.mp (fun h ↦ hw ⟨fun h' ↦ (hp.not_gt h').elim, fun h' ↦ (h.not_gt h').elim⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hg; apply lt_of_lt_of_le _ (le_abs_self _)
      nlinarith only [h, mul_lt_mul_of_pos_left hg (Nat.cast_pos.mpr ht)]
  · rw [show -2 * γ ^ 2 * t = -(2 * t * γ ^ 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [Real.add_one_le_exp (2 * t * γ ^ 2)]

/-- **Concrete verification and comparison repetition counts.**
For bit length $b>0$, applying the preceding majority bound to $4096b$ verifier runs gives
error at most $1/(64b)$. Applying it to $10240b^4$ comparison trials at half the promised
gap gives error at most $1/3$. A comparison trial needs just one (amplified) verifier call.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.11(4), p. 46;
the specific polynomial repetition budgets are sufficient estimates here, not constants stated in
the exercise. -/
theorem budgets (b : ℕ) (hb : 0 < b) :
    2 / (1 + 2 * (4096 * b : ℝ) * (1 / 8) ^ 2) ≤ 1 / (64 * b) ∧
    2 / (1 + 2 * (10240 * (b : ℝ) ^ 4) * (1 / (64 * b ^ 2)) ^ 2) ≤ 1 / 3 := by
  constructor <;> field_simp <;> nlinarith [show (0 : ℝ) < b by exact_mod_cast hb]

end Complexity.PrimeInterval
