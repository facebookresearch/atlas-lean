/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Finite sampling variance of a stationary doubly stochastic walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101. Vadhan proves a concentration inequality for bounded scores along
an expander walk. The exact finite variance identity, geometric bounds and behavior of negative
modes are proved here rather than quoted as the Chernoff bound.
-/

public section

namespace MathlibExt.Probability.StationaryWalkVariance

open Finset Matrix MathlibExt.Combinatorics.SpectralExpander

variable {V : Type*} [Fintype V] (P : Matrix V V ℝ)

/-- **Conditional mass of the arrival sequence.** For a real transition matrix on a finite
vertex set, $x$ fixed, and $n$ successive arrivals, multiply the transition entries along the
trajectory starting at $x$. The empty arrival list has weight one. Nonnegative entries and row
sums of one are imposed when these weights are interpreted probabilistically.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, samples successive walk vertices. This finite mass enumerates its
transitions without requiring reversibility. -/
@[expose] def weight (x : V) : (n : ℕ) → (Fin n → V) → ℝ
  | 0, _ => 1
  | n + 1, w => P x (w 0) * weight (w 0) n (fun k ↦ w k.succ)

/-- **Sum including the initial observation.** For a real observable on a finite state space,
start at $x$ and take $n$ transitions with given arrivals. Sum the resulting $n+1$ values;
there is one sample, not zero samples, when $n=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, averages values at visited vertices. Here the start is recorded
separately from the following arrivals. -/
@[expose] def total (f : V → ℝ) (x : V) (n : ℕ) (w : Fin n → V) := f x + ∑ k, f (w k)

private lemma splitSum {n : ℕ} (F : (Fin (n + 1) → V) → ℝ) :
    ∑ w, F w = ∑ j, ∑ r : Fin n → V, F (Fin.cons j r) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ V)).sum_comp, Fintype.sum_prod_type]; rfl

omit [Fintype V] in
private lemma add_head (f : V → ℝ) (x j : V) {n} (r : Fin n → V) :
    total f x (n + 1) (Fin.cons j r) = f x + total f j n r := by
  simp only [total, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

variable [DecidableEq V]

/-- **Path probabilities sum to one from each start.** On a finite state space with decidable
equality and doubly stochastic real matrix, all conditional trajectory weights are nonnegative
and have total one at every finite horizon. Taking the uniform average over a nonempty space
therefore gives the uniform-start law used below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98. The normalization here is for the explicit finite trajectory masses
rather than an independent sample model. -/
theorem law (hp : P ∈ doublyStochastic ℝ V) (x : V) (n : ℕ) :
    (∀ w, 0 ≤ weight P x n w) ∧ ∑ w, weight P x n w = 1 := by
  induction n generalizing x with
  | zero => simp [weight]
  | succ n ih =>
    refine ⟨fun w ↦ mul_nonneg (hp.1 x _) ((ih _).1 _), ?_⟩
    rw [splitSum]; simp only [weight, Fin.cons_zero, Fin.cons_succ, ← mul_sum, (ih _).2, mul_one]
    exact sum_row_of_mem_doublyStochastic hp x

/-- **Signed stationary lag moment.** For a finite state space with decidable equality,
a row transition matrix and a real observable, use $\langle f,P^h f\rangle/N$. For a doubly
stochastic kernel started uniformly and a centered observable this is the time-lag covariance;
the sign is not discarded. Lag zero gives the one-sample variance in that setting.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, bounds a tail rather than stating these moments. This definition fixes
the row-matrix and uniform normalization conventions. -/
@[expose] noncomputable def lag (f : V → ℝ) (h : ℕ) : ℝ := f ⬝ᵥ ((P ^ h) *ᵥ f) / Fintype.card V

/-- **Endpoint product on an actual stationary lag segment.** For a nonempty finite state space
with decidable equality, a doubly stochastic real row kernel, a real observable and $h$ steps,
the uniform-start expectation of the first value times the last value is $C_h$. In particular
this is a signed covariance for centered observables, including at lag zero. The algebraic
equality itself does not require stochasticity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, uses uniform-start walk samples. This exact endpoint calculation for
their lag segment is proved here. -/
theorem lag_path (f : V → ℝ) (h : ℕ) :
    (∑ x, ∑ w : Fin h → V,
      weight P x h w * (f x * f (Fin.cons (α := fun _ ↦ V) x w (Fin.last h)))) /
      Fintype.card V = lag P f h := by
  have endpoint (n : ℕ) (x : V) : (∑ w : Fin n → V,
      weight P x n w * f (Fin.cons (α := fun _ ↦ V) x w (Fin.last n))) = (P ^ n *ᵥ f) x := by
    induction n generalizing x with
    | zero => simp [weight]
    | succ n ih =>
      rw [splitSum, pow_succ', ← mulVec_mulVec]; apply sum_congr rfl; intro j _
      rw [← ih, mul_sum]; apply sum_congr rfl; intro r _
      simp only [weight, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last, mul_assoc]
  apply congrArg (· / (Fintype.card V : ℝ)); apply sum_congr rfl; intro x _
  rw [← endpoint, mul_sum]; apply sum_congr rfl; intro w _; ring

private abbrev first (f : V → ℝ) (n : ℕ) (x : V) := ∑ w, weight P x n w * total f x n w
private abbrev second (f : V → ℝ) (n : ℕ) (x : V) := ∑ w, weight P x n w * (total f x n w) ^ 2

/-- **Uniform-start second moment of the path sum.** On a finite state space, average
the squared sum of $n+1$ observations over every initial vertex and every length-$n$ arrival
sequence with its actual path mass. For a centered observable and doubly stochastic transition
this is the variance of the sum. Division by $(n+1)^2$ gives the sample-mean variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, treats a bounded-observable tail. The second moment here is computed
on that sampling law for arbitrary real observables. -/
noncomputable def sumMoment (f : V → ℝ) (n : ℕ) : ℝ := (∑ x, second P f n x) / Fintype.card V

private lemma first_eq (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) (n : ℕ) :
    first P f n = ∑ k ∈ range (n + 1), P ^ k *ᵥ f := by
  induction n with
  | zero => funext x; simp [first, total, weight]
  | succ n ih =>
    funext x; unfold first; rw [splitSum]
    have loc j : (∑ r : Fin n → V, weight P x (n + 1) (Fin.cons j r) *
        total f x (n + 1) (Fin.cons j r)) =
        P x j * (f x + first P f n j) := by
      simp only [weight, Fin.cons_zero, Fin.cons_succ, add_head, first, mul_assoc, mul_add,
        sum_add_distrib, ← mul_sum, ← sum_mul, (law P hp _ _).2, one_mul]
    simp_rw [loc, mul_add, sum_add_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hp, one_mul]
    rw [sum_range_succ', pow_zero, one_mulVec, Pi.add_apply]
    change f x + (P *ᵥ first P f n) x = _
    rw [ih, mulVec_sum]; simp only [Finset.sum_apply, mulVec_mulVec, ← pow_succ']; ring

/-- **A centered stationary path sum has expectation zero.** For a doubly stochastic matrix
on a nonempty finite state space with decidable equality, the uniform-start sum of $n+1$
observations of a centered real function has mean zero for every $n$, including $n=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, p. 98, centers the sampled average at the uniform vertex mean. Here this is
verified by averaging the finite conditional sums. -/
theorem centered_sum (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) (hf : ∑ i, f i = 0)
    (n : ℕ) : (∑ x, ∑ w, weight P x n w * total f x n w) / Fintype.card V = 0 := by
  change (∑ x, first P f n x) / _ = 0
  rw [first_eq P hp]; simp only [Finset.sum_apply]; rw [sum_comm]
  simp only [sum_mulVec_of_mem_doublyStochastic ((doublyStochastic ℝ V).pow_mem hp _), hf,
    sum_const_zero, zero_div]

private lemma increment (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) (n : ℕ) :
    sumMoment P f (n + 1) = sumMoment P f n + lag P f 0 +
      2 * ∑ k ∈ range (n + 1), lag P f (k + 1) := by
  have loc (x j : V) : (∑ r : Fin n → V, weight P x (n + 1) (Fin.cons j r) *
      (total f x (n + 1) (Fin.cons j r)) ^ 2) = P x j *
        ((f x) ^ 2 + 2 * f x * first P f n j + second P f n j) := by
    have iden (w u : ℝ) : (P x j * w) * (f x + u) ^ 2 = P x j *
        (w * (f x) ^ 2 + (2 * f x) * (w * u) + w * u ^ 2) := by ring
    simp only [weight, Fin.cons_zero, Fin.cons_succ, add_head, iden, ← mul_sum, sum_add_distrib,
      ← sum_mul, (law P hp _ _).2, one_mul, first, second]
  have eq x : second P f (n + 1) x = (f x) ^ 2 + 2 * f x * (P *ᵥ first P f n) x +
      (P *ᵥ second P f n) x := by
    unfold second; rw [splitSum]; simp_rw [loc]
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hp,
      one_mul, mulVec, dotProduct]
    congr 1; congr 1; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  have cross : (∑ x, 2 * f x * (P *ᵥ first P f n) x) =
      2 * ∑ k ∈ range (n + 1), f ⬝ᵥ ((P ^ (k + 1)) *ᵥ f) := by
    rw [first_eq P hp, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_mulVec, ← pow_succ', dotProduct, mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro x _; ring
  simp only [sumMoment, eq, sum_add_distrib, sum_mulVec_of_mem_doublyStochastic hp, cross,
    lag, pow_zero, one_mulVec, ← sum_div]
  simp only [dotProduct, ← sq]; ring

private abbrev triangle (c : ℕ → ℝ) (n : ℕ) := ∑ k ∈ range n, ((n : ℝ) - k) * c (k + 1)
private lemma triangle_succ (c : ℕ → ℝ) (n : ℕ) :
    triangle c (n + 1) = triangle c n + ∑ k ∈ range (n + 1), c (k + 1) := by
  simp only [triangle, sum_range_succ, Nat.cast_succ]
  have eq k : ((n : ℝ) + 1 - k) * c (k + 1) = ((n : ℝ) - k) * c (k + 1) + c (k + 1) := by ring
  simp only [eq, sum_add_distrib]; ring

/-- **Exact finite variance of a stationary path sum.** On a finite state space with
decidable equality, let $P$ be any doubly stochastic row kernel and $f$ any centered real
observable. With $t=n+1$ observations from the uniform start, the sum has variance
$tC_0+2\sum_{h=1}^{t-1}(t-h)C_h$, where $C_h=\langle f,P^hf\rangle/N$. Centering is needed
only to interpret the second moment as variance, not for the identity itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101, gives a Chernoff tail bound with additive spectral slack. This
signed finite-lag identity is derived here instead. -/
theorem lag_identity (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) (n : ℕ) :
    sumMoment P f n = (n + 1 : ℝ) * lag P f 0 +
      2 * ∑ k ∈ range n, ((n : ℝ) - k) * lag P f (k + 1) := by
  induction n with
  | zero => simp [sumMoment, second, total, weight, lag, dotProduct, sq]
  | succ n ih =>
    rw [increment P hp, ih]
    have h := triangle_succ (lag P f) n; unfold triangle at h; rw [h]; push_cast; ring

/-- **Finite geometric variance multiplier.** For $t\ge1$ samples and a real lag ratio $r\ne1$,
this is $t(1 + r) / (1 - r)-2r(1 - r^t) / (1 - r) ^ 2$. Multiplying by one-sample variance gives the
variance of the sum for an eigenfunction with eigenvalue $r$. Negative ratios keep their sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101, is an exponential tail bound. The finite correction in this
second-moment multiplier is calculated here. -/
@[expose] noncomputable def multiplier (r : ℝ) (t : ℕ) :=
  t * (1 + r) / (1 - r) - 2 * r * (1 - r ^ t) / (1 - r) ^ 2

private lemma geometric (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    (n + 1 : ℝ) + 2 * triangle (fun h ↦ r ^ h) n = multiplier r (n + 1) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction n with
  | zero => simp [triangle, multiplier]; field_simp; ring
  | succ n ih =>
    rw [triangle_succ]; simp only [pow_succ r, ← sum_mul]
    have geo := geom_sum_mul_neg r (n + 1)
    simp only [multiplier, Nat.cast_succ] at ih ⊢
    rw [pow_succ r (n + 1)]; field_simp at ih ⊢
    linear_combination ih + 2 * r * (1 - r) * geo

private lemma lag0 (f : V → ℝ) : lag P f 0 = (f ⬝ᵥ f) / Fintype.card V := by simp [lag]
private lemma lag_nn (f : V → ℝ) : 0 ≤ lag P f 0 := by
  rw [lag0]; exact div_nonneg (sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Nat.cast_nonneg _)

private lemma lag_bound (hp : P ∈ doublyStochastic ℝ V) {l : ℝ} (hl : 0 ≤ l)
    (hP : IsSpectralBound P l) (f : V → ℝ) (hf : ∑ i, f i = 0) (h : ℕ) :
    |lag P f h| ≤ l ^ h * lag P f 0 := by
  have iter (n : ℕ) : let y := P ^ n *ᵥ f; y ⬝ᵥ y ≤ (l ^ n) ^ 2 * (f ⬝ᵥ f) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      have step := hP (P ^ n *ᵥ f)
        ((sum_mulVec_of_mem_doublyStochastic ((doublyStochastic ℝ V).pow_mem hp n)).trans hf)
      apply step.trans; exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq (by
        rw [pow_succ]; ring)
  let y := P ^ h *ᵥ f
  have nn : 0 ≤ f ⬝ᵥ f := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have cs : (f ⬝ᵥ y) ^ 2 ≤ (f ⬝ᵥ f) * (y ⬝ᵥ y) := by
    simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ f y
  have absBound : |f ⬝ᵥ y| ≤ l ^ h * (f ⬝ᵥ f) := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hl _) nn)
    have b := iter h; change y ⬝ᵥ y ≤ _ at b
    nlinarith only [cs, mul_le_mul_of_nonneg_left b nn]
  rw [lag0, lag, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) :
    (0 : ℝ) ≤ Fintype.card V), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right absBound (Nat.cast_nonneg _)

/-- **Finite and simplified sample-mean variance bounds.** On a finite state space
with decidable equality, take a doubly stochastic real row kernel, a centered real $f$ and a
Euclidean contraction bound $0\le λ<1$ on centered real observables. For $t=n+1$ stationary
samples the variance of their mean is at most $C_0$ times the finite multiplier divided by
$t^2$, and hence at most $(C_0/t)(1+λ) / (1-λ)$. No reversibility or range bound on $f$ is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101, controls a bounded-observable tail beyond $λ+ε$. This is instead
a finite variance guarantee from absolute lag estimates. -/
theorem variance_bound (hp : P ∈ doublyStochastic ℝ V) {l : ℝ} (hl : 0 ≤ l)
    (hlt : l < 1) (hP : IsSpectralBound P l) (f : V → ℝ) (hf : ∑ i, f i = 0) (n : ℕ) :
    let t : ℝ := n + 1
    sumMoment P f n / t ^ 2 ≤ lag P f 0 * multiplier l (n + 1) / t ^ 2 ∧
    lag P f 0 * multiplier l (n + 1) / t ^ 2 ≤ lag P f 0 / t * (1 + l) / (1 - l) := by
  intro t
  have h0 := lag_nn P f; have ht : 0 < t := by dsimp [t]; positivity
  constructor
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _); rw [lag_identity P hp, ← geometric l hlt.ne]
    have b := sum_le_sum (s := range n) fun k hk ↦ mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (lag_bound P hp hl hP f hf (k + 1)))
      (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hk).le) : 0 ≤ (n : ℝ) - k)
    simp only [← mul_assoc, ← sum_mul] at b
    dsimp only [triangle]; linarith only [b]
  · have corr : 0 ≤ 2 * l * (1 - l ^ (n + 1)) / (1 - l) ^ 2 := by
      apply div_nonneg _ (sq_nonneg _); exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (pow_le_one₀ hl hlt.le))
    have h := mul_le_mul_of_nonneg_left (sub_le_self (t * (1 + l) / (1 - l)) corr) h0
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    convert h using 1 <;> dsimp [multiplier, t] <;> push_cast <;> field_simp

/-- **Exact variance for a signed eigenmode.** For a doubly stochastic real kernel on a finite
state space with decidable equality, suppose $Pf=rf$ for some real $r\ne1$. Then
for $n+1$ uniform-start samples their sum has second moment $C_0$ times the finite multiplier
at $r$ itself, not at $|r|$. For centered $f$ this is variance. The equality includes negative
$r$ without requiring the chain to be reversible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101, does not specify these signed coefficients. The eigenmode
identity is obtained here by evaluating every lag exactly. -/
theorem eigen_variance (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) {r : ℝ}
    (hr : r ≠ 1) (he : P *ᵥ f = r • f) (n : ℕ) :
    sumMoment P f n = lag P f 0 * multiplier r (n + 1) := by
  have e (k : ℕ) : P ^ k *ᵥ f = r ^ k • f := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, he, smul_smul, pow_succ]
  have lc (k : ℕ) : lag P f k = r ^ k * lag P f 0 := by
    rw [lag0, lag, e, dotProduct_smul, smul_eq_mul]; ring
  rw [lag_identity P hp, ← geometric r hr]
  simp_rw [lc (_ + 1)]; simp only [triangle, ← mul_assoc, ← sum_mul]; ring

/-- **Asymptotic scaled variance of an eigenfunction.** For a finite nonempty uniform-start
walk with decidable vertex equality and a doubly stochastic real kernel, let $Pf=rf$ with
$|r|<1$. The second moment of the sum divided by the sample count tends to
$C_0(1 + r) / (1 - r)$. For a centered observable this is the limit of the sample-mean variance
times the number of samples. Negative $r$ can reduce it below the independent-sample value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Theorem 4.22, pp. 98–101, gives a tail bound; the signed asymptotic coefficient here
follows from the exact finite eigenmode correction. -/
theorem scaled_limit (hp : P ∈ doublyStochastic ℝ V) (f : V → ℝ) {r : ℝ}
    (hr : |r| < 1) (he : P *ᵥ f = r • f) :
    Filter.Tendsto (fun n ↦ sumMoment P f n / (n + 1 : ℝ)) Filter.atTop
      (nhds (lag P f 0 * ((1 + r) / (1 - r)))) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp (Filter.tendsto_add_atTop_nat 1)
  have num := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (2 * r)
  have den := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have h := (num.div_const ((1 - r) ^ 2)).div_atTop den
  have lim := ((tendsto_const_nhds (x := (1 + r) / (1 - r))).sub h).const_mul (lag P f 0)
  rw [sub_zero] at lim; apply lim.congr; intro n
  rw [eigen_variance P hp f (abs_lt.mp hr).2.ne he]
  simp only [Function.comp_apply, multiplier, Nat.cast_succ]
  field_simp

end MathlibExt.Probability.StationaryWalkVariance
