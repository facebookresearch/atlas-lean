/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.AbsorptionPath
public import Domains.Biology.PopulationGenetics.Selection
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fixation probabilities of the Wright–Fisher chain with diploid viability selection

A population of `N` diploid adults carries `2N` genes at one locus with alleles `A` and `a`; the
state `i ∈ {0, 1, …, 2N}` is the number of copies of `A`. With `p = i / (2N)`, the gametes unite
at random into zygotes in Hardy–Weinberg proportions, the zygotes of genotypes `AA`, `Aa` and `aa`
survive with viabilities `w_AA > 0`, `w_Aa ≥ 0` and `w_aa > 0` (`Viabilities`), and `N` adults are
drawn at random from the infinitely many survivors. The numbers `n₁`, `n₂`, `n₃` of `AA`, `Aa` and
`aa` adults then have the trinomial probabilities

`P_i(n₁, n₂, n₃) = N! / (n₁! n₂! n₃!) (p² w_AA / w̄)^{n₁} (2p(1 - p) w_Aa / w̄)^{n₂}
  ((1 - p)² w_aa / w̄)^{n₃}`

(`trinomialProb`), with `w̄ = p² w_AA + 2p(1 - p) w_Aa + (1 - p)² w_aa` the mean fitness
(`diploidMeanFitness`), and the next state is `j = 2n₁ + n₂`, with probability

`P(j | i) = ∑_{k = 0}^{⌊j/2⌋} P_i(k, j - 2k, N - j + k)`

(`transitionProb`), a term with `N - j + k < 0` being `0`.

* `viabilityWF`: these probabilities form a stochastic matrix on `{0, 1, …, 2N}`.
* `viabilityWF_prob_zero_zero`, `viabilityWF_prob_last_last`: the states `0` and `2N` are
  absorbing.
* `viabilityWF_prob_last_pos`: every state `0 < i < 2N` moves to `2N` in one step with positive
  probability.
* `fixationProb_spec`: the fixation probabilities `u_i` (`fixationProb`, the absorption
  probabilities at `2N`) satisfy `u_i = ∑_j P(j | i) u_j` for every state, `u_0 = 0` and
  `u_{2N} = 1`, and they are the only solution of the equations at `0 < i < 2N` with these
  boundary values.
* `measureReal_exists_eq_last`: for any Markov chain with this transition matrix started at `i`,
  `u_i` is the probability that `A` is eventually fixed.

## References

* J. Felsenstein, *Theoretical Evolutionary Genetics*, GENOME 562 course text, University of
  Washington, version of December 2019, Section VII.8, pp. 320–322.
* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition, American
  Mathematical Society (1997), Section 11.2 (freely distributed version of 4 July 2006).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped Nat
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness)

namespace Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection

/-- **Viabilities of the three genotypes.** Real numbers $w_{AA}$, $w_{Aa}$ and $w_{aa}$, the
viabilities of the genotypes $AA$, $Aa$ and $aa$, with $w_{AA} > 0$, $w_{Aa} \ge 0$ and
$w_{aa} > 0$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, "The Wright-Fisher model with selection", p. 320 (the viabilities $w_{AA}$,
$w_{Aa}$ and $w_{aa}$); the conditions $w_{AA} > 0$ and $w_{aa} > 0$ are added here. -/
structure Viabilities where
  /-- The viability of `AA`. -/
  AA : ℝ
  /-- The viability of `Aa`. -/
  Aa : ℝ
  /-- The viability of `aa`. -/
  aa : ℝ
  AA_pos : 0 < AA
  Aa_nonneg : 0 ≤ Aa
  aa_pos : 0 < aa

/-- **Trinomial sampling probability.** For natural numbers $N$, $n_1$, $n_2$, $n_3$, viabilities
$w$ and a real number $p$,

$$\frac{N!}{n_1!\,n_2!\,n_3!}\Bigl(\frac{p^2 w_{AA}}{\bar w}\Bigr)^{n_1}\Bigl(\frac{2p(1 - p)
w_{Aa}}{\bar w}\Bigr)^{n_2}\Bigl(\frac{(1 - p)^2 w_{aa}}{\bar w}\Bigr)^{n_3},$$

where $\bar w$ is `diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]]`, which is
$p^2 w_{AA} + 2p(1 - p) w_{Aa} + (1 - p)^2 w_{aa}$, and $0^0 = 1$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, p. 321, (VII-71). -/
noncomputable def trinomialProb (N : ℕ) (w : Viabilities) (p : ℝ) (n₁ n₂ n₃ : ℕ) : ℝ :=
  (N ! : ℝ) / (n₁ ! * n₂ ! * n₃ !) *
    (p ^ 2 * w.AA / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]]) ^ n₁ *
    (2 * p * (1 - p) * w.Aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]]) ^ n₂ *
    ((1 - p) ^ 2 * w.aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]]) ^ n₃

/-- **Transition probability of the Wright–Fisher chain with viability selection.** For natural
numbers $N$, $i$, $j$ and viabilities $w$, with $p = i/(2N)$ ($p = 0$ when $N = 0$),

$$\sum_{k = 0}^{\lfloor j/2 \rfloor} T(k,\ j - 2k,\ N - j + k),$$

where $T(n_1, n_2, n_3)$ is `trinomialProb N w p n₁ n₂ n₃` and a term with $N - j + k < 0$ is $0$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, p. 321, (VII-72); the value $0$ of a term with $N - j + k < 0$ is added here. -/
noncomputable def transitionProb (N : ℕ) (w : Viabilities) (i j : ℕ) : ℝ :=
  ∑ k ∈ range (j / 2 + 1),
    if j ≤ N + k then trinomialProb N w ((i : ℝ) / (2 * N)) k (j - 2 * k) (N + k - j) else 0

section MeanFitness

variable (w : Viabilities) (p : ℝ)

private theorem meanFitness_eq :
    diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]] =
      p ^ 2 * w.AA + 2 * p * (1 - p) * w.Aa + (1 - p) ^ 2 * w.aa := by
  simp [diploidMeanFitness, Fin.sum_univ_two]
  ring

variable {p}

private theorem meanFitness_pos (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]] := by
  rw [meanFitness_eq]
  have h1 : 0 ≤ 2 * p * (1 - p) * w.Aa :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) w.Aa_nonneg
  have h2 : 0 < p ^ 2 * w.AA + (1 - p) ^ 2 * w.aa := by
    rcases eq_or_lt_of_le hp0 with rfl | hp
    · simp [w.aa_pos]
    · have := mul_pos (pow_pos hp 2) w.AA_pos
      nlinarith [mul_nonneg (sq_nonneg (1 - p)) w.aa_pos.le]
  linarith

end MeanFitness

-- The frequency `i / (2N)` of a state `i ≤ 2N` lies in `[0, 1]`.
private theorem freq_mem {N i : ℕ} (hi : i ≤ 2 * N) :
    0 ≤ (i : ℝ) / (2 * N) ∧ (i : ℝ) / (2 * N) ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by positivity)]
    exact_mod_cast hi

-- Every trinomial probability at a frequency in `[0, 1]` is nonnegative.
private theorem trinomialProb_nonneg (N : ℕ) (w : Viabilities) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (n₁ n₂ n₃ : ℕ) : 0 ≤ trinomialProb N w p n₁ n₂ n₃ := by
  have hw := meanFitness_pos w hp0 hp1
  have h1p : 0 ≤ 1 - p := by linarith
  unfold trinomialProb
  have := w.AA_pos
  have := w.Aa_nonneg
  have := w.aa_pos
  positivity

-- The trinomial theorem, in the form of a double sum over `k + l ≤ N`.
private theorem sum_sum_trinomial (N : ℕ) (a b c : ℝ) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N - k + 1),
      (N ! : ℝ) / (k ! * l ! * (N - k - l)!) * a ^ k * b ^ l * c ^ (N - k - l) =
      (a + b + c) ^ N := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ N - k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [Nat.cast_choose ℝ hkN, Nat.cast_choose ℝ hl', Nat.sub_sub]
  have h1 : ((N - k)! : ℝ) ≠ 0 := by positivity
  field_simp

-- The probabilities of the next state sum to `1`: grouping the triples `(n₁, n₂, n₃)` with
-- `n₁ + n₂ + n₃ = N` by `j = 2 n₁ + n₂` gives the trinomial expansion of `(a + b + c)^N`.
private theorem sum_transitionProb (N : ℕ) (w : Viabilities) {i : ℕ} (hi : i ≤ 2 * N) :
    ∑ j ∈ range (2 * N + 1), transitionProb N w i j = 1 := by
  obtain ⟨hp0, hp1⟩ := freq_mem hi
  set p : ℝ := (i : ℝ) / (2 * N)
  set T := trinomialProb N w p
  -- extend the inner sums to `k ≤ N`
  have hstep1 : ∀ j ∈ range (2 * N + 1),
      transitionProb N w i j =
        ∑ k ∈ range (N + 1), if 2 * k ≤ j ∧ j ≤ N + k then T k (j - 2 * k) (N + k - j) else 0 := by
    intro j hj
    have hj' : j ≤ 2 * N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [transitionProb, ← Finset.sum_filter, ← Finset.sum_filter]
    · congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  -- for each `k`, substitute `j = 2k + l`
  have hstep2 : ∀ k ∈ range (N + 1),
      (∑ j ∈ range (2 * N + 1),
        if 2 * k ≤ j ∧ j ≤ N + k then T k (j - 2 * k) (N + k - j) else 0) =
        ∑ l ∈ range (N - k + 1), T k l (N - k - l) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← Finset.sum_filter]
    have hset : (range (2 * N + 1)).filter (fun j => 2 * k ≤ j ∧ j ≤ N + k) =
        Finset.Ico (2 * k) (N + k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range, show N + k + 1 - 2 * k = N - k + 1 by omega]
    refine Finset.sum_congr rfl fun l hl => ?_
    congr 1 <;> omega
  rw [Finset.sum_congr rfl hstep2]
  have hw := meanFitness_pos w hp0 hp1
  have key := sum_sum_trinomial N
    (p ^ 2 * w.AA / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]])
    (2 * p * (1 - p) * w.Aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]])
    ((1 - p) ^ 2 * w.aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]])
  have hsum : p ^ 2 * w.AA / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]] +
      2 * p * (1 - p) * w.Aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]] +
      (1 - p) ^ 2 * w.aa / diploidMeanFitness ![p, 1 - p] ![![w.AA, w.Aa], ![w.Aa, w.aa]] = 1 := by
    rw [← add_div, ← add_div, div_eq_one_iff_eq hw.ne', meanFitness_eq]
  rw [hsum, one_pow] at key
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [T, trinomialProb]

/-- **The Wright–Fisher chain with viability selection.** For a natural number $N$ and
viabilities $w$, the stochastic matrix on the states $\{0, 1, \dots, 2N\}$ whose entry in row $i$
and column $j$ is `transitionProb N w i j`.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, p. 321, (VII-72) (the transition probabilities $P(j \mid i)$); that they form a
stochastic matrix is derived here. -/
noncomputable def viabilityWF (N : ℕ) (w : Viabilities) : StochasticMatrix (2 * N) where
  prob i j := transitionProb N w i j
  nonneg i j := by
    obtain ⟨hp0, hp1⟩ := freq_mem (Nat.lt_succ_iff.1 i.2)
    exact Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact trinomialProb_nonneg N w hp0 hp1 _ _ _
      · exact le_rfl
  row_sum i := by
    rw [← sum_transitionProb N w (Nat.lt_succ_iff.1 i.2), ← Fin.sum_univ_eq_sum_range]

-- The entry in row `i` and column `j` of `viabilityWF N w` is `transitionProb N w i j`.
theorem viabilityWF_prob (N : ℕ) (w : Viabilities) (i j : Fin (2 * N + 1)) :
    (viabilityWF N w).prob i j = transitionProb N w i j :=
  rfl

/-- **The state $0$ is absorbing.** In the Wright–Fisher chain with viability selection, the
entry in row $0$ and column $0$ is $1$: $P(0 \mid 0) = 1$.

Source: derived here; J. Felsenstein, *Theoretical Evolutionary Genetics* (version of
December 2019), Section VII.8, p. 322, gives the corresponding boundary value $u_0 = 0$, since
$A$ can never fix in a population that carries no copy of it. -/
theorem viabilityWF_prob_zero_zero (N : ℕ) (w : Viabilities) : (viabilityWF N w).prob 0 0 = 1 := by
  have hw := meanFitness_pos w (p := 0) le_rfl zero_le_one
  rw [viabilityWF_prob]
  simp only [Fin.val_zero, transitionProb, Nat.zero_div, zero_add, Finset.range_one,
    Finset.sum_singleton, zero_le, ite_true, CharP.cast_eq_zero, zero_div, trinomialProb]
  rw [meanFitness_eq] at hw ⊢
  simp only [mul_zero, Nat.sub_zero, add_zero]
  have hden : (0 : ℝ) ^ 2 * w.AA + 0 * (1 - 0) * w.Aa + (1 - 0) ^ 2 * w.aa = w.aa := by ring
  rw [hden]
  simp [w.aa_pos.ne', Nat.factorial_ne_zero]

/-- **The state $2N$ is absorbing.** In the Wright–Fisher chain with viability selection, the
entry in row $2N$ and column $2N$ is $1$: $P(2N \mid 2N) = 1$.

Source: derived here; J. Felsenstein, *Theoretical Evolutionary Genetics* (version of
December 2019), Section VII.8, p. 322, gives the corresponding boundary value $u_{2N} = 1$, since
fixation has occurred as soon as $A$ is the only allele present. -/
theorem viabilityWF_prob_last_last (N : ℕ) (w : Viabilities) :
    (viabilityWF N w).prob (Fin.last (2 * N)) (Fin.last (2 * N)) = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact viabilityWF_prob_zero_zero 0 w
  have hp : ((2 * N : ℕ) : ℝ) / (2 * N) = 1 := by
    rw [div_eq_one_iff_eq (by positivity)]
    push_cast
    ring
  have hw := meanFitness_pos w (p := 1) zero_le_one le_rfl
  rw [viabilityWF_prob, Fin.val_last, transitionProb, hp,
    Finset.sum_eq_single N (fun k hk hkN => by
      have := Finset.mem_range.1 hk
      rw [ite_eq_right (by omega)]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
    ite_eq_left (by omega)]
  simp only [trinomialProb, show N + N - 2 * N = 0 by omega, show 2 * N - 2 * N = 0 by omega]
  rw [meanFitness_eq] at hw ⊢
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, add_zero, one_pow, one_mul, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
  rw [div_self w.AA_pos.ne', one_pow, div_self (by positivity), mul_one]

/-- **Every inner state reaches $2N$ in one step.** In the Wright–Fisher chain with viability
selection, for every state $0 < i < 2N$ the entry in row $i$ and column $2N$ is positive:
$P(2N \mid i) > 0$.

Source: derived here: only the term with $k = N$ of `transitionProb` survives, the trinomial
probability that all $N$ adults are $AA$. -/
theorem viabilityWF_prob_last_pos (N : ℕ) (w : Viabilities) {i : Fin (2 * N + 1)}
    (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < 2 * N) :
    0 < (viabilityWF N w).prob i (Fin.last (2 * N)) := by
  have hN : 0 < N := by omega
  obtain ⟨hp0, hp1⟩ := freq_mem (N := N) hiN.le
  have hp : 0 < (i : ℝ) / (2 * N) := by
    have : (0 : ℝ) < i := by exact_mod_cast hi0
    positivity
  have hw := meanFitness_pos w hp0 hp1
  rw [viabilityWF_prob, Fin.val_last, transitionProb,
    Finset.sum_eq_single N (fun k hk hkN => by
      have := Finset.mem_range.1 hk
      rw [ite_eq_right (by omega)]) (fun h => absurd (Finset.mem_range.2 (by omega)) h),
    ite_eq_left (by omega)]
  simp only [trinomialProb, show N + N - 2 * N = 0 by omega, show 2 * N - 2 * N = 0 by omega,
    pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
  rw [div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)), one_mul]
  exact pow_pos (div_pos (mul_pos (pow_pos hp 2) w.AA_pos) hw) N

/-- **Fixation probability.** For a natural number $N$, viabilities $w$ and a state
$i \in \{0, 1, \dots, 2N\}$, the absorption probability
`StochasticMatrix.absorptionProb (viabilityWF N w) i (Fin.last (2 * N))`, the limit as
$t \to \infty$ of the entry in row $i$ and column $2N$ of the $t$-th power of `viabilityWF N w`.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, p. 322, "Exact fixation probabilities" (the fixation probabilities $u_i$);
C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised edition (1997),
Section 11.2, Theorem 11.6 (the absorption probabilities $b_{ij}$). -/
noncomputable def fixationProb (N : ℕ) (w : Viabilities) (i : Fin (2 * N + 1)) : ℝ :=
  (viabilityWF N w).absorptionProb i (Fin.last (2 * N))

-- The fixation probability is the `limUnder` of the powers of the underlying matrix.
private theorem fixationProb_eq_limUnder (N : ℕ) (w : Viabilities) (i : Fin (2 * N + 1)) :
    fixationProb N w i =
      limUnder atTop fun n => ((viabilityWF N w).toMatrix ^ n) i (Fin.last (2 * N)) := by
  simp only [fixationProb, StochasticMatrix.absorptionProb, StochasticMatrix.matPow_eq_pow]

/-- **Fixation probabilities of the Wright–Fisher chain with viability selection.** Let
$N \ge 1$, let $w$ be viabilities with $w_{AA} > 0$, $w_{Aa} \ge 0$ and $w_{aa} > 0$, let
$P(j \mid i)$ be the transition probabilities of the chain (`viabilityWF`), and let $u_i$ be its
fixation probabilities (`fixationProb`). Then $u_i = \sum_j P(j \mid i)\,u_j$ for every state $i$,
$u_0 = 0$ and $u_{2N} = 1$, and $u$ is the only real vector $x$ on $\{0, 1, \dots, 2N\}$ with
$x_0 = 0$, $x_{2N} = 1$ and $x_i = \sum_j P(j \mid i)\,x_j$ for $0 < i < 2N$.

Source: J. Felsenstein, *Theoretical Evolutionary Genetics* (version of December 2019),
Section VII.8, p. 322, (VII-73) and the boundary values $u_0 = 0$ and $u_{2N} = 1$; the
uniqueness is derived here, from the maximum principle
`Matrix.limUnder_pow_apply_eq_of_harmonic` with the absorbing states $0$ and $2N$, which every
inner state reaches in one step (`viabilityWF_prob_last_pos`); C. M. Grinstead and J. L. Snell,
*Introduction to Probability*, 2nd revised edition (1997), Section 11.2, give the same for
absorbing chains: the absorption probabilities are $(I - Q)^{-1} R$ (Theorem 11.6), and they
satisfy the first-step equations (Exercise 34). -/
theorem fixationProb_spec {N : ℕ} (hN : 0 < N) (w : Viabilities) :
    (∀ i, fixationProb N w i = ∑ j, (viabilityWF N w).prob i j * fixationProb N w j) ∧
      fixationProb N w 0 = 0 ∧ fixationProb N w (Fin.last (2 * N)) = 1 ∧
      ∀ x : Fin (2 * N + 1) → ℝ, x 0 = 0 → x (Fin.last (2 * N)) = 1 →
        (∀ i : Fin (2 * N + 1), 0 < (i : ℕ) → (i : ℕ) < 2 * N →
          x i = ∑ j, (viabilityWF N w).prob i j * x j) →
        x = fixationProb N w := by
  set P := viabilityWF N w
  have hP := P.toMatrix_mem_rowStochastic
  have hlast : P.toMatrix (Fin.last (2 * N)) (Fin.last (2 * N)) = 1 :=
    viabilityWF_prob_last_last N w
  have hzero : P.toMatrix 0 0 = 1 := viabilityWF_prob_zero_zero N w
  have hne : (0 : Fin (2 * N + 1)) ≠ Fin.last (2 * N) := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  refine ⟨fun i => ?_, ?_, ?_, fun x hx0 hxN hx => ?_⟩
  · simp_rw [fixationProb_eq_limUnder]
    exact Matrix.limUnder_pow_apply_eq_sum_of_absorbing hP hlast i
  · rw [fixationProb_eq_limUnder]
    exact Matrix.limUnder_pow_apply_eq_zero_of_absorbing hP hzero hne
  · rw [fixationProb_eq_limUnder]
    exact Matrix.limUnder_pow_apply_self_of_absorbing hP hlast
  · set B : Set (Fin (2 * N + 1)) := {0, Fin.last (2 * N)}
    have hinner : ∀ y ∉ B, 0 < (y : ℕ) ∧ (y : ℕ) < 2 * N := by
      intro y hy
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      refine ⟨Nat.pos_of_ne_zero fun h => hy.1 (Fin.ext h), ?_⟩
      have := y.2
      exact lt_of_le_of_ne (by omega) fun h => hy.2 (Fin.ext (by simpa using h))
    funext y
    refine (Matrix.limUnder_pow_apply_eq_of_harmonic hP (B := B) ?_ ?_ (z := Fin.last (2 * N))
      (by simp [B]) (fun y hy => hx y (hinner y hy).1 (hinner y hy).2) hxN ?_ y).symm.trans
      (fixationProb_eq_limUnder N w y).symm
    · intro b hb
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact hzero
      · exact hlast
    · intro y hy
      refine ⟨1, Fin.last (2 * N), by simp [B], ?_⟩
      rw [pow_one]
      exact viabilityWF_prob_last_pos N w (hinner y hy).1 (hinner y hy).2
    · intro b hb hbz
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact hx0
      · exact absurd rfl hbz

/-- **Fixation probability along the paths of the chain.** Let $\mu$ be a probability measure and
let $X$ be a Markov chain under $\mu$ with the transition matrix of the Wright–Fisher chain with
viability selection (`IsFiniteMarkovChain X (viabilityWF N w) ℱ μ`) that starts with $i$ copies
of $A$ almost surely. Then the probability that $A$ is eventually fixed is the fixation
probability $u_i$ (`fixationProb N w i`): $\mu(\exists t,\ X_t = 2N) = u_i$.

Source: derived here, from
`MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain.measureReal_exists_eq_absorptionProb`
and `viabilityWF_prob_last_last`; J. Felsenstein, *Theoretical Evolutionary Genetics* (version of
December 2019), Section VII.8, p. 322, defines $u_i$ as the probability that $A$ becomes fixed
given that the population starts with $i$ copies. -/
theorem measureReal_exists_eq_last {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {w : Viabilities} {X : ℕ → Ω → Fin (2 * N + 1)}
    {ℱ : Filtration ℕ m} (hX : IsFiniteMarkovChain X (viabilityWF N w) ℱ μ)
    {i : Fin (2 * N + 1)} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) :
    μ.real {ω | ∃ t, X t ω = Fin.last (2 * N)} = fixationProb N w i :=
  hX.measureReal_exists_eq_absorptionProb h0 (viabilityWF_prob_last_last N w)

end Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection
