/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Log-rank scores of mutated gene sets

A survival cohort of `m` patients is sorted by survival time, `t₁ < ⋯ < tₘ` (no ties), and
carries censoring indicators `cⱼ ∈ {0, 1}` (`cⱼ = 1` when the death of patient `j` is observed).
A binary mutation matrix `M` over a finite gene set `G` records whether gene `g` is mutated in
patient `j`. For a set `S ⊆ G` of genes, the coverage indicator `xˢ` marks the patients with a
mutation in at least one gene of `S`, and `m₁ = ∑ⱼ xˢⱼ` counts them. The log-rank statistic
comparing mutated and unmutated patients is Eq. (1) of Altieri, Hansen and Vandin (patients are
listed in increasing order of survival time, which is all the statistic uses of the times),

`V(x) = ∑ⱼ cⱼ (xⱼ - (m₁ - ∑_{i<j} xᵢ) / (m - j + 1))`,

and the score of `S` is `w(S) = V(xˢ) / √(m₁ (m - m₁))`. Patients are indexed by `Fin m`, so
patient `j : Fin m` is the source's patient `j + 1` and its denominator `m - j + 1` is
`m - j` here, which is at least `1`.

## Main declarations

* `logRank`, `score`: the log-rank statistic `V` and the score `w`;
* `nullStdFactor`, `logRankStdDev`: the censoring factor `f(c)` and the null standard deviation
  `σ(x, c) = √(m₁ (m - m₁)) f(c)`;
* `logRank_eq_sum_mul_weight`: `V(x) = ∑ᵢ xᵢ aᵢ(c)` with
  `aᵢ(c) = cᵢ - ∑_{j ≤ i} cⱼ / (m - j + 1)`;
* `logRank_coverage_union`: inclusion and exclusion for `V(x^{S ∪ T})`, which makes the score
  non-additive over gene sets;
* `logRank_eq_zero_of_mutatedCount_eq_zero`, `logRank_eq_zero_of_mutatedCount_eq`: `V = 0` when
  no patient or every patient is mutated;
* `connectedKSetAtLeast_top_iff`, `isMaxConnectedKSet_top_iff`: on the complete interaction graph
  the max connected `k`-set problem is the max `k`-set problem, for `k ≥ 1`;
* `maxKSetLogRankDec`, `maxConnectedKSetLogRankDec`: the threshold decision versions of the two
  problems over the canonical bitstring encoding;
* `ConnectedKSetInstance.MaxDegreeLe`, `maxConnectedKSetLogRankMaxDegreeDec`: interaction graphs
  of maximum degree at most `C n^{1/γ}`, and the max connected `k`-set problem restricted to them;
* `maxConnectedKSetLogRankDec_completeEdges`: the complete-graph instance of a max `k`-set
  instance with `k ≥ 1` has the same answer.

## References

* F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
  subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
  (2019), 265, <https://doi.org/10.3389/fgene.2019.00265>, PMCID PMC6468148, Section 2.1:
  Eq. (1), the standard deviation `σ(x, c)`, its factorization `σ(xˢ, c) = σ(xˢ) f(c)`, the score
  `w(S)`, and the max `k`-set and max connected `k`-set log-rank problems.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ConnectedKSetLogRank

open Finset

section LogRank

variable {m : ℕ}

/-- **Mutated count.** For a $0$-$1$ vector $x = (x_1, \dots, x_m)$ over $m$ patients, the
mutated count is $m_1 = \sum_{j=1}^m x_j$, the number of patients with $x_j = 1$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, where $m_1 = |P_1|$. -/
def mutatedCount (x : Fin m → Bool) : ℕ := ∑ j, (x j).toNat

/-- **Mutated patients before a patient.** For a $0$-$1$ vector $x$ over the patients
$0, \dots, m - 1$, in increasing order of survival time, and a patient $j$, this is
$\sum_{i < j} x_i$, the number of mutated patients who die or are censored before $j$.

Source: the inner sum of Eq. (1) of Altieri, Hansen and Vandin, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1. -/
def mutatedBefore (x : Fin m → Bool) (j : Fin m) : ℕ := ∑ i with i < j, (x i).toNat

/-- **Log-rank statistic.** Let $m$ patients be sorted by survival time with no ties, let
$c_j \in \{0, 1\}$ be the censoring indicator of patient $j$ ($c_j = 1$ when its death is
observed) and $x_j \in \{0, 1\}$ its population ($x_j = 1$ for the population $P_1$), and let
$m_1 = \sum_j x_j$. The log-rank statistic is

$$V(x, c) = \sum_{j=1}^m c_j \left(x_j - \frac{m_1 - \sum_{i=1}^{j-1} x_i}{m - j + 1}\right).$$

Here patient $j$ is `j : Fin m`, the source's patient $j + 1$, so its denominator is $m - j$,
at least $1$; no division by zero occurs. True is $1$ and false is $0$.

Source: Altieri, Hansen and Vandin, *NoMAS: a computational approach to find mutated subnetworks
associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10 (2019) 265
(PMC6468148), Section 2.1, Eq. (1). -/
noncomputable def logRank (x c : Fin m → Bool) : ℝ :=
  ∑ j, ((c j).toNat : ℝ) *
    (((x j).toNat : ℝ) - ((mutatedCount x : ℝ) - mutatedBefore x j) / ((m : ℝ) - (j : ℕ)))

/-- **Log-rank weight of a patient.** For censoring indicators $c$ of $m$ patients sorted by
survival time, the weight of patient $i$ is

$$a_i(c) = c_i - \sum_{j=1}^{i} \frac{c_j}{m - j + 1},$$

with patients numbered $1, \dots, m$ as in the source; for `i : Fin m` the sum runs over the
patients `j ≤ i` with denominator $m - j$. It depends on the censoring vector only, and
`logRank_eq_sum_mul_weight` writes the log-rank statistic as $\sum_i x_i a_i(c)$.

Source: a rearrangement of Eq. (1) of Altieri, Hansen and Vandin, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1. -/
noncomputable def logRankWeight (c : Fin m → Bool) (i : Fin m) : ℝ :=
  ((c i).toNat : ℝ) - ∑ j with j ≤ i, ((c j).toNat : ℝ) / ((m : ℝ) - (j : ℕ))

/-- **Censoring factor of the null variance.** For censoring indicators $c$ of $m$ patients
sorted by survival time,

$$f(c)^2 = \frac{1}{m(m-1)} \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right).$$

It does not depend on the populations. For $m \le 1$ the factor $m (m - 1)$ is $0$ and the value
is $0$ (division by zero is zero), a convention: the source's formula is undefined there.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the formula for $f(c)$. -/
noncomputable def nullVarianceFactor (c : Fin m → Bool) : ℝ :=
  ((∑ j, ((c j).toNat : ℝ)) - ∑ j, ((c j).toNat : ℝ) / ((m : ℝ) - (j : ℕ))) / ((m : ℝ) * (m - 1))

/-- **Censoring factor of the null standard deviation.** For censoring indicators $c$ of $m$
patients sorted by survival time,

$$f(c) = \sqrt{\frac{1}{m(m-1)}
  \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right)},$$

the square root of `nullVarianceFactor`, which is $0$ for $m \le 1$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1. -/
noncomputable def nullStdFactor (c : Fin m → Bool) : ℝ := √(nullVarianceFactor c)

/-- **Null standard deviation of the log-rank statistic.** For populations $x$ and censoring
indicators $c$ of $m$ patients sorted by survival time, with $m_1 = \sum_j x_j$, the standard
deviation of the log-rank statistic under the null hypothesis is

$$\sigma(x, c) = \sqrt{m_1 (m - m_1)} \, f(c),$$

with $f(c)$ the censoring factor `nullStdFactor`. By `logRankStdDev_eq_sqrt` this is the
source's $\sqrt{\frac{m_0 m_1}{m(m-1)} \left(\sum_j c_j - \sum_j \frac{c_j}{m-j+1}\right)}$
with $m_0 = m - m_1$; it is $0$ when $m_1 = 0$, $m_1 = m$ or $m \le 1$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1. -/
noncomputable def logRankStdDev (x c : Fin m → Bool) : ℝ :=
  √((mutatedCount x : ℝ) * ((m : ℝ) - mutatedCount x)) * nullStdFactor c

theorem mutatedCount_le (x : Fin m → Bool) : mutatedCount x ≤ m := by
  calc mutatedCount x ≤ ∑ _j : Fin m, 1 :=
        Finset.sum_le_sum fun j _ => Bool.toNat_le (x j)
    _ = m := by simp

/-- **The mutated count of the all-unmutated vector is zero, and conversely.** A $0$-$1$ vector
$x$ has $m_1 = \sum_j x_j = 0$ exactly when $x_j = 0$ for every patient $j$. -/
theorem mutatedCount_eq_zero_iff (x : Fin m → Bool) :
    mutatedCount x = 0 ↔ ∀ j, x j = false := by
  simp [mutatedCount, Finset.sum_eq_zero_iff]

/-- **The mutated count is $m$ exactly for the all-mutated vector.** A $0$-$1$ vector $x$ over
$m$ patients has $m_1 = \sum_j x_j = m$ exactly when $x_j = 1$ for every patient $j$. -/
theorem mutatedCount_eq_iff (x : Fin m → Bool) :
    mutatedCount x = m ↔ ∀ j, x j = true := by
  have h : ∑ _j : Fin m, 1 = m := by simp
  constructor
  · intro hx j
    have hle : ∀ i ∈ (univ : Finset (Fin m)), (x i).toNat ≤ 1 := fun i _ => Bool.toNat_le (x i)
    have := (Finset.sum_eq_sum_iff_of_le hle).1 (hx.trans h.symm) j (mem_univ j)
    simpa using this
  · intro hx
    simp [mutatedCount, hx]

/-- **Linear form of the log-rank statistic.** For populations $x$ and censoring indicators $c$
of $m$ patients sorted by survival time, the log-rank statistic is linear in the indicator $x$:

$$V(x, c) = \sum_{i=1}^m x_i \, a_i(c), \qquad
a_i(c) = c_i - \sum_{j=1}^{i} \frac{c_j}{m - j + 1},$$

because $m_1 - \sum_{i < j} x_i = \sum_{i \ge j} x_i$. The weights $a_i(c)$ (`logRankWeight`)
depend on the censoring vector only.

Source: a rearrangement of Eq. (1) of Altieri, Hansen and Vandin, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1. -/
theorem logRank_eq_sum_mul_weight (x c : Fin m → Bool) :
    logRank x c = ∑ i, ((x i).toNat : ℝ) * logRankWeight c i := by
  have key : ∀ j : Fin m, (mutatedCount x : ℝ) - mutatedBefore x j =
      ∑ i with j ≤ i, ((x i).toNat : ℝ) := by
    intro j
    have h := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin m)) (fun i => i < j)
      (fun i => ((x i).toNat : ℝ))
    simp only [not_lt] at h
    simp only [mutatedCount, mutatedBefore, Nat.cast_sum, ← h]
    ring
  simp only [logRank, logRankWeight, key, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have hj : ∀ j : Fin m, ((c j).toNat : ℝ) *
        ((∑ i with j ≤ i, ((x i).toNat : ℝ)) / ((m : ℝ) - (j : ℕ))) =
        ∑ i, if j ≤ i then
          ((x i).toNat : ℝ) * (((c j).toNat : ℝ) / ((m : ℝ) - (j : ℕ))) else 0 := by
      intro j
      rw [show ∀ a s d : ℝ, a * (s / d) = s * (a / d) from fun a s d => by ring,
        Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- **Log-rank statistic with no mutated patient.** If no patient is mutated ($m_1 = 0$), the
log-rank statistic is $V(x, c) = 0$ for every censoring vector $c$. -/
theorem logRank_eq_zero_of_mutatedCount_eq_zero {x : Fin m → Bool} (hx : mutatedCount x = 0)
    (c : Fin m → Bool) : logRank x c = 0 := by
  rw [mutatedCount_eq_zero_iff] at hx
  simp [logRank_eq_sum_mul_weight, hx]

/-- **Log-rank statistic with every patient mutated.** If every patient is mutated ($m_1 = m$),
the log-rank statistic is $V(x, c) = 0$ for every censoring vector $c$: each patient's term is
$c_j (1 - (m - j + 1) / (m - j + 1)) = 0$. -/
theorem logRank_eq_zero_of_mutatedCount_eq {x : Fin m → Bool} (hx : mutatedCount x = m)
    (c : Fin m → Bool) : logRank x c = 0 := by
  have hc : mutatedCount x = m := hx
  rw [mutatedCount_eq_iff] at hx
  have hb : ∀ j : Fin m, mutatedBefore x j = (j : ℕ) := by
    intro j
    simp [mutatedBefore, hx, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : ((m : ℝ) - (j : ℕ)) ≠ 0 := by
    have : (j : ℕ) < m := j.isLt
    have : ((j : ℕ) : ℝ) < m := by exact_mod_cast this
    linarith
  rw [hb, hc, hx, div_self hj]
  simp

/-- **The log-rank weights sum to zero.** For censoring indicators $c$ of $m$ patients sorted by
survival time, $\sum_{i=1}^m a_i(c) = 0$: the all-mutated vector has log-rank statistic $0$. -/
theorem sum_logRankWeight (c : Fin m → Bool) : ∑ i, logRankWeight c i = 0 := by
  have h := logRank_eq_zero_of_mutatedCount_eq (x := fun _ => true)
    ((mutatedCount_eq_iff _).2 fun _ => rfl) c
  simpa [logRank_eq_sum_mul_weight] using h

theorem nullVarianceFactor_nonneg (c : Fin m → Bool) : 0 ≤ nullVarianceFactor c := by
  unfold nullVarianceFactor
  apply div_nonneg
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    have hj : (1 : ℝ) ≤ (m : ℝ) - (j : ℕ) := by
      have : (j : ℕ) + 1 ≤ m := j.isLt
      have : ((j : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast this
      linarith
    have hc : (0 : ℝ) ≤ (c j).toNat := Nat.cast_nonneg _
    have : ((c j).toNat : ℝ) / ((m : ℝ) - (j : ℕ)) ≤ (c j).toNat :=
      div_le_self hc hj
    linarith
  · rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity

/-- **Factorization of the null standard deviation.** For populations $x$ and censoring
indicators $c$ of $m$ patients sorted by survival time, with $m_1 = \sum_j x_j$ and
$m_0 = m - m_1$,

$$\sigma(x, c) = \sqrt{\frac{m_0 m_1}{m(m-1)}
  \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right)},$$

the source's formula, which it rewrites as $\sigma(x, c) = \sqrt{m_1 (m - m_1)} \, f(c)$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1. -/
theorem logRankStdDev_eq_sqrt (x c : Fin m → Bool) :
    logRankStdDev x c = √(((m : ℝ) - mutatedCount x) * mutatedCount x / ((m : ℝ) * (m - 1)) *
      ((∑ j, ((c j).toNat : ℝ)) - ∑ j, ((c j).toNat : ℝ) / ((m : ℝ) - (j : ℕ)))) := by
  have h1 : (0 : ℝ) ≤ (mutatedCount x : ℝ) * ((m : ℝ) - mutatedCount x) := by
    have : (mutatedCount x : ℝ) ≤ m := by exact_mod_cast mutatedCount_le x
    have : (0 : ℝ) ≤ mutatedCount x := Nat.cast_nonneg _
    nlinarith
  rw [logRankStdDev, nullStdFactor, ← Real.sqrt_mul h1, nullVarianceFactor]
  congr 1
  ring

/-- **Variance of the log-rank statistic under the null.** For populations $x$ and censoring
indicators $c$ of $m$ patients sorted by survival time, with $m_1 = \sum_j x_j$,
$\sigma(x, c)^2 = m_1 (m - m_1) f(c)^2$. -/
theorem logRankStdDev_sq (x c : Fin m → Bool) :
    logRankStdDev x c ^ 2 =
      (mutatedCount x : ℝ) * ((m : ℝ) - mutatedCount x) * nullVarianceFactor c := by
  have h1 : (0 : ℝ) ≤ (mutatedCount x : ℝ) * ((m : ℝ) - mutatedCount x) := by
    have : (mutatedCount x : ℝ) ≤ m := by exact_mod_cast mutatedCount_le x
    have : (0 : ℝ) ≤ mutatedCount x := Nat.cast_nonneg _
    nlinarith
  rw [logRankStdDev, nullStdFactor, mul_pow, Real.sq_sqrt h1,
    Real.sq_sqrt (nullVarianceFactor_nonneg c)]

end LogRank

section Genes

variable {G : Type*} {m : ℕ}

/-- **Coverage indicator of a gene set.** For a binary mutation matrix $M$ over genes $G$ and $m$
patients ($M_{g,j} = 1$ when gene $g$ is mutated in patient $j$) and a set $S \subseteq G$ of
genes, $x^S_j = 1$ when at least one gene of $S$ is mutated in patient $j$, and $x^S_j = 0$
otherwise. A patient mutated in several genes of $S$ counts once: $x^S$ is the indicator of a
union of patient sets.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the vector $x^S$ and the populations $P_1^S$ and $P_0^S$. -/
def coverage (M : G → Fin m → Bool) (S : Finset G) (j : Fin m) : Bool :=
  decide (∃ g ∈ S, M g j = true)

/-- **Log-rank score of a gene set.** For a binary mutation matrix $M$ over genes $G$ and $m$
patients sorted by survival time, censoring indicators $c$ and a set $S \subseteq G$ of genes,
with coverage indicator $x^S$ and $m_1 = \sum_j x^S_j$, the score of $S$ is

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}}.$$

It is the normalized log-rank statistic $V(x^S, c) / \sigma(x^S, c)$ times the censoring factor
$f(c)$, which does not depend on $S$ (`logRank_div_logRankStdDev`). When $m_1 = 0$ or $m_1 = m$
the denominator is $0$, and so is $V(x^S, c)$ (`score_eq_zero_of_mutatedCount_eq_zero`,
`score_eq_zero_of_mutatedCount_eq`): the score is $0$ there.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the score $w(S) = V(x^S) / \sigma(x^S)$ with $\sigma(x^S) = \sqrt{m_1 (m - m_1)}$. -/
noncomputable def score (M : G → Fin m → Bool) (c : Fin m → Bool) (S : Finset G) : ℝ :=
  logRank (coverage M S) c /
    √((mutatedCount (coverage M S) : ℝ) * ((m : ℝ) - mutatedCount (coverage M S)))

/-- **Coverage of a union.** For a binary mutation matrix $M$ and gene sets $S$ and $T$, a
patient is covered by $S \cup T$ exactly when it is covered by $S$ or by $T$:
$x^{S \cup T}_j = \max(x^S_j, x^T_j)$. -/
theorem coverage_union [DecidableEq G] (M : G → Fin m → Bool) (S T : Finset G) (j : Fin m) :
    coverage M (S ∪ T) j = (coverage M S j || coverage M T j) := by
  by_cases hS : ∃ g ∈ S, M g j = true <;> by_cases hT : ∃ g ∈ T, M g j = true <;>
    simp_all [coverage, or_and_right, exists_or]

/-- **Inclusion and exclusion for the log-rank statistic of a union.** For a binary mutation
matrix $M$ over $m$ patients sorted by survival time, censoring indicators $c$ and gene sets $S$
and $T$,

$$V(x^{S \cup T}, c) = V(x^S, c) + V(x^T, c) - \sum_{i=1}^m x^S_i x^T_i \, a_i(c),$$

with the log-rank weights $a_i(c)$ (`logRankWeight`). The correction runs over the patients
mutated both in a gene of $S$ and in a gene of $T$: a patient mutated in two genes counts once,
so the statistic, and the score, are not additive over gene sets. -/
theorem logRank_coverage_union [DecidableEq G] (M : G → Fin m → Bool) (c : Fin m → Bool)
    (S T : Finset G) :
    logRank (coverage M (S ∪ T)) c = logRank (coverage M S) c + logRank (coverage M T) c -
      ∑ i, ((coverage M S i && coverage M T i).toNat : ℝ) * logRankWeight c i := by
  simp only [logRank_eq_sum_mul_weight, coverage_union, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases coverage M S i <;> cases coverage M T i <;> simp

/-- **Additivity over gene sets with disjoint mutated patients.** For a binary mutation matrix
$M$ over $m$ patients sorted by survival time, censoring indicators $c$ and gene sets $S$ and $T$
such that no patient is mutated both in a gene of $S$ and in a gene of $T$,
$V(x^{S \cup T}, c) = V(x^S, c) + V(x^T, c)$. -/
theorem logRank_coverage_union_of_disjoint [DecidableEq G] (M : G → Fin m → Bool)
    (c : Fin m → Bool) {S T : Finset G}
    (h : ∀ i, coverage M S i = true → coverage M T i = false) :
    logRank (coverage M (S ∪ T)) c = logRank (coverage M S) c + logRank (coverage M T) c := by
  rw [logRank_coverage_union]
  have : ∀ i, (coverage M S i && coverage M T i) = false := by
    intro i
    cases hS : coverage M S i
    · rfl
    · simp [h i hS]
  simp [this]

/-- **Score with no mutated patient.** If no patient is mutated in a gene of $S$ ($m_1 = 0$; for
instance $S = \emptyset$), the score is $w(S) = 0$. -/
theorem score_eq_zero_of_mutatedCount_eq_zero (M : G → Fin m → Bool) (c : Fin m → Bool)
    {S : Finset G} (h : mutatedCount (coverage M S) = 0) : score M c S = 0 := by
  simp [score, logRank_eq_zero_of_mutatedCount_eq_zero h]

/-- **Score with every patient mutated.** If every patient is mutated in a gene of $S$
($m_1 = m$), the score is $w(S) = 0$. -/
theorem score_eq_zero_of_mutatedCount_eq (M : G → Fin m → Bool) (c : Fin m → Bool)
    {S : Finset G} (h : mutatedCount (coverage M S) = m) : score M c S = 0 := by
  simp [score, logRank_eq_zero_of_mutatedCount_eq h]

/-- **Score of the empty gene set.** The empty set covers no patient, so $w(\emptyset) = 0$. -/
@[simp]
theorem score_empty (M : G → Fin m → Bool) (c : Fin m → Bool) : score M c ∅ = 0 :=
  score_eq_zero_of_mutatedCount_eq_zero M c ((mutatedCount_eq_zero_iff _).2 fun _ => by
    simp [coverage])

/-- **Normalized log-rank statistic and score.** For a binary mutation matrix $M$, censoring
indicators $c$ and a gene set $S$, the normalized log-rank statistic is the score divided by the
censoring factor: $V(x^S, c) / \sigma(x^S, c) = w(S) / f(c)$. Since $f(c)$ does not depend on
$S$, maximizing the normalized statistic over gene sets maximizes $w$ when $f(c) > 0$. -/
theorem logRank_div_logRankStdDev (M : G → Fin m → Bool) (c : Fin m → Bool) (S : Finset G) :
    logRank (coverage M S) c / logRankStdDev (coverage M S) c = score M c S / nullStdFactor c := by
  rw [logRankStdDev, score, div_div]

end Genes

section Problems

variable {G : Type*} {m : ℕ}

/-- **Gene sets of size $k$ scoring at least $B$.** For a binary mutation matrix $M$ over genes
$G$, censoring indicators $c$, a size $k$ and a threshold $B$, some set $S \subseteq G$ of $k$
genes has score $w(S) \ge B$. This is the threshold version of the max $k$-set log-rank problem,
which asks for a set of $k$ genes maximizing $w(S)$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the max $k$-set log-rank problem. -/
def KSetAtLeast (M : G → Fin m → Bool) (c : Fin m → Bool) (k : ℕ) (B : ℝ) : Prop :=
  ∃ S : Finset G, S.card = k ∧ B ≤ score M c S

/-- **Connected gene sets of size $k$ scoring at least $B$.** For an interaction graph $I$ on
genes $G$, a binary mutation matrix $M$, censoring indicators $c$, a size $k$ and a threshold
$B$, some set $S \subseteq G$ of $k$ genes whose induced subgraph $I[S]$ is connected has score
$w(S) \ge B$. Connectedness is Mathlib's `SimpleGraph.Connected`, which requires a nonempty
vertex set: the empty set is not connected, so for $k = 0$ this never holds. This is the
threshold version of the max connected $k$-set log-rank problem.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the max connected $k$-set log-rank problem. -/
def ConnectedKSetAtLeast (I : SimpleGraph G) (M : G → Fin m → Bool) (c : Fin m → Bool) (k : ℕ)
    (B : ℝ) : Prop :=
  ∃ S : Finset G, S.card = k ∧ (I.induce (S : Set G)).Connected ∧ B ≤ score M c S

/-- **Optimal solutions of the max $k$-set log-rank problem.** A set $S$ of $k$ genes is optimal
when $w(T) \le w(S)$ for every set $T$ of $k$ genes.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1. -/
def IsMaxKSet (M : G → Fin m → Bool) (c : Fin m → Bool) (k : ℕ) (S : Finset G) : Prop :=
  S.card = k ∧ ∀ T : Finset G, T.card = k → score M c T ≤ score M c S

/-- **Optimal solutions of the max connected $k$-set log-rank problem.** For an interaction graph
$I$, a set $S$ of $k$ genes inducing a connected subgraph of $I$ is optimal when $w(T) \le w(S)$
for every set $T$ of $k$ genes inducing a connected subgraph of $I$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1. -/
def IsMaxConnectedKSet (I : SimpleGraph G) (M : G → Fin m → Bool) (c : Fin m → Bool) (k : ℕ)
    (S : Finset G) : Prop :=
  S.card = k ∧ (I.induce (S : Set G)).Connected ∧
    ∀ T : Finset G, T.card = k → (I.induce (T : Set G)).Connected → score M c T ≤ score M c S

/-- **Connected sets of the complete graph.** In the complete graph on $G$, a set $S$ of genes
induces a connected subgraph exactly when $S$ is nonempty. -/
theorem induce_top_connected_iff (S : Finset G) :
    ((⊤ : SimpleGraph G).induce (S : Set G)).Connected ↔ S.Nonempty := by
  rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
  exact ⟨fun ⟨⟨g, hg⟩⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨⟨g, hg⟩⟩⟩

/-- **Complete interaction graphs: threshold version.** If the interaction graph is complete and
$k \ge 1$, some connected set of $k$ genes has score at least $B$ exactly when some set of $k$
genes does: on the complete graph the max connected $k$-set log-rank problem is the max $k$-set
log-rank problem.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the remark after the definition of the max connected $k$-set log-rank problem. -/
theorem connectedKSetAtLeast_top_iff (M : G → Fin m → Bool) (c : Fin m → Bool) {k : ℕ}
    (hk : 0 < k) (B : ℝ) :
    ConnectedKSetAtLeast ⊤ M c k B ↔ KSetAtLeast M c k B := by
  constructor
  · rintro ⟨S, hS, -, hB⟩
    exact ⟨S, hS, hB⟩
  · rintro ⟨S, hS, hB⟩
    refine ⟨S, hS, (induce_top_connected_iff S).2 ?_, hB⟩
    rw [← Finset.card_pos, hS]
    exact hk

/-- **Complete interaction graphs: optimal solutions.** If the interaction graph is complete and
$k \ge 1$, the optimal solutions of the max connected $k$-set log-rank problem are exactly those
of the max $k$-set log-rank problem.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the remark after the definition of the max connected $k$-set log-rank problem. -/
theorem isMaxConnectedKSet_top_iff (M : G → Fin m → Bool) (c : Fin m → Bool) {k : ℕ}
    (hk : 0 < k) (S : Finset G) :
    IsMaxConnectedKSet ⊤ M c k S ↔ IsMaxKSet M c k S := by
  have hconn : ∀ T : Finset G, T.card = k → ((⊤ : SimpleGraph G).induce (T : Set G)).Connected :=
    fun T hT => (induce_top_connected_iff T).2 (by rw [← Finset.card_pos, hT]; exact hk)
  constructor
  · rintro ⟨hS, -, hmax⟩
    exact ⟨hS, fun T hT => hmax T hT (hconn T hT)⟩
  · rintro ⟨hS, hmax⟩
    exact ⟨hS, hconn S hS, fun T hT _ => hmax T hT⟩

end Problems

section Decision

open MetaMathlibExt

/-- **Instances of the max $k$-set log-rank decision problem.** An instance is a quadruple
$(c, R, k, (s, a, b))$ of

* the censoring list $c = (c_1, \dots, c_m)$ of the $m$ patients, listed in increasing order of
  survival time ($c_j$ true when the death of patient $j$ is observed);
* the list $R$ of the $n$ rows of the mutation matrix, row $g$ listing for gene $g$ whether it is
  mutated in each patient;
* the size $k$;
* the threshold $B = (-1)^s a / b$, with $s$ a sign bit and $a, b$ natural numbers.

Survival times are given by the order of the patients: with no ties, the source takes them to be
$t_j = j$. -/
abbrev KSetInstance := List Bool × List (List Bool) × ℕ × (Bool × ℕ × ℕ)

namespace KSetInstance

/-- The number $m$ of patients of an instance, the length of its censoring list. -/
abbrev numPatients (i : KSetInstance) : ℕ := i.1.length

/-- The number $n$ of genes of an instance, the number of rows of its mutation matrix. -/
abbrev numGenes (i : KSetInstance) : ℕ := i.2.1.length

/-- The censoring indicators $c_j$ of an instance. -/
def censoring (i : KSetInstance) (j : Fin i.numPatients) : Bool := i.1.get j

/-- The mutation matrix of an instance: $M_{g,j}$ is entry $j$ of row $g$, read as false (not
mutated) past the end of a row that is too short. -/
def mutation (i : KSetInstance) (g : Fin i.numGenes) (j : Fin i.numPatients) : Bool :=
  (i.2.1.get g).getD j false

/-- The size $k$ of an instance. -/
def size (i : KSetInstance) : ℕ := i.2.2.1

/-- The threshold $B = (-1)^s a / b$ of an instance $(c, R, k, (s, a, b))$, as a real number;
it is $0$ when $b = 0$. -/
noncomputable def threshold (i : KSetInstance) : ℝ :=
  (if i.2.2.2.1 then -1 else 1) * ((i.2.2.2.2.1 : ℝ) / i.2.2.2.2.2)

/-- **Well-formed max $k$-set log-rank instances.** An instance $(c, R, k, (s, a, b))$ is
well-formed when every row of $R$ has one entry for each of the $m$ patients and $b > 0$. -/
def WellFormed (i : KSetInstance) : Prop :=
  (∀ r ∈ i.2.1, r.length = i.1.length) ∧ 0 < i.2.2.2.2.2

/-- **Yes-instances of the max $k$-set log-rank problem.** Some set $S$ of $k$ genes of the
instance has score $w(S) \ge B$ (`KSetAtLeast`). -/
def Feasible (i : KSetInstance) : Prop :=
  KSetAtLeast i.mutation i.censoring i.size i.threshold

end KSetInstance

/-- **Instances of the max connected $k$-set log-rank decision problem.** An instance is a pair
$(E, (c, R, k, (s, a, b)))$ of a list $E$ of ordered pairs of natural numbers, the edges of the
interaction graph on the genes $0, \dots, n - 1$, and a max $k$-set log-rank instance
(`KSetInstance`). -/
abbrev ConnectedKSetInstance := List (ℕ × ℕ) × KSetInstance

namespace ConnectedKSetInstance

/-- The interaction graph of an instance $(E, i)$: genes $u \ne v$ are adjacent when $(u, v)$ or
$(v, u)$ lies in $E$. -/
def graph (i : ConnectedKSetInstance) : SimpleGraph (Fin i.2.numGenes) :=
  SimpleGraph.fromRel fun u v => ((u : ℕ), (v : ℕ)) ∈ i.1

/-- **Well-formed max connected $k$-set log-rank instances.** An instance $(E, i)$ is well-formed
when $i$ is (`KSetInstance.WellFormed`), $E$ has no repeated entries, and every pair $(u, v)$ in
$E$ satisfies $u < n$, $v < n$, $u \ne v$ and $(v, u) \notin E$, for the number $n$ of genes. -/
def WellFormed (i : ConnectedKSetInstance) : Prop :=
  i.2.WellFormed ∧ i.1.Nodup ∧
    ∀ e ∈ i.1, e.1 < i.2.numGenes ∧ e.2 < i.2.numGenes ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.1

/-- **Yes-instances of the max connected $k$-set log-rank problem.** Some set $S$ of $k$ genes
inducing a connected subgraph of the interaction graph has score $w(S) \ge B$
(`ConnectedKSetAtLeast`). -/
def Feasible (i : ConnectedKSetInstance) : Prop :=
  ConnectedKSetAtLeast i.graph i.2.mutation i.2.censoring i.2.size i.2.threshold

open Classical in
/-- **Interaction graphs of maximum degree at most $C n^{1/\gamma}$.** For reals $\gamma$ and
$C$, every vertex of the interaction graph of an instance with $n$ genes has degree at most
$C n^{1/\gamma}$ (real power). For $\gamma > 1$ and a constant $C$ these are the graphs of
maximum degree $O(n^{1/\gamma})$: their vertices of largest degree, the hubs, have degree
$O(n^{1/\gamma})$, and no vertex has more.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, Theorem 2, on graphs with at least one node (a hub) of degree $O(n^{1/c})$. -/
def MaxDegreeLe (γ C : ℝ) (i : ConnectedKSetInstance) : Prop :=
  ∀ v : Fin i.2.numGenes, (i.graph.degree v : ℝ) ≤ C * (i.2.numGenes : ℝ) ^ (1 / γ)

end ConnectedKSetInstance

open Classical in
/-- **The max $k$-set log-rank problem as a decision problem.** It accepts a bitstring $x$
exactly when $x$ decodes, under the canonical bitstring encoding of instances
$(c, R, k, (s, a, b))$ (`KSetInstance`), to a well-formed instance with a set $S$ of $k$ genes of
score $w(S) \ge (-1)^s a / b$; it rejects every bitstring that does not decode to an instance.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the max $k$-set log-rank problem. -/
noncomputable def maxKSetLogRankDec : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := KSetInstance) x with
  | some i => decide (i.WellFormed ∧ i.Feasible)
  | none => false

open Classical in
/-- **The max connected $k$-set log-rank problem as a decision problem.** It accepts a bitstring
$x$ exactly when $x$ decodes, under the canonical bitstring encoding of instances
$(E, (c, R, k, (s, a, b)))$ (`ConnectedKSetInstance`), to a well-formed instance with a set $S$
of $k$ genes inducing a connected subgraph of the interaction graph and of score
$w(S) \ge (-1)^s a / b$; it rejects every bitstring that does not decode to an instance.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, the max connected $k$-set log-rank problem. -/
noncomputable def maxConnectedKSetLogRankDec : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := ConnectedKSetInstance) x with
  | some i => decide (i.WellFormed ∧ i.Feasible)
  | none => false

open Classical in
/-- **The max connected $k$-set log-rank problem on graphs of maximum degree at most
$C n^{1/\gamma}$.** For reals $\gamma$ and $C$, this decision problem accepts a bitstring $x$
exactly when $x$ decodes to a well-formed max connected $k$-set log-rank instance
(`ConnectedKSetInstance`) whose interaction graph, on $n$ genes, has every vertex of degree at
most $C n^{1/\gamma}$ (`ConnectedKSetInstance.MaxDegreeLe`), and which has a set $S$ of $k$ genes
inducing a connected subgraph with score $w(S) \ge (-1)^s a / b$. It rejects every other
bitstring, those that decode to no instance included.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1, Theorem 2, on graphs with at least one node (a hub) of degree $O(n^{1/c})$, read as
graphs whose maximum degree, that of the hub, is $O(n^{1/c})$. -/
noncomputable def maxConnectedKSetLogRankMaxDegreeDec (γ C : ℝ) :
    ComplexityTheory.DecisionProblem :=
  fun x =>
    match BitstringEncoding.bitDecode (α := ConnectedKSetInstance) x with
    | some i => decide (i.WellFormed ∧ i.MaxDegreeLe γ C ∧ i.Feasible)
    | none => false

theorem maxKSetLogRankDec_bitEncode (i : KSetInstance) :
    maxKSetLogRankDec (BitstringEncoding.bitEncode i) = true ↔ i.WellFormed ∧ i.Feasible := by
  simp [maxKSetLogRankDec]

theorem maxConnectedKSetLogRankDec_bitEncode (i : ConnectedKSetInstance) :
    maxConnectedKSetLogRankDec (BitstringEncoding.bitEncode i) = true ↔
      i.WellFormed ∧ i.Feasible := by
  simp [maxConnectedKSetLogRankDec]

theorem maxConnectedKSetLogRankMaxDegreeDec_bitEncode (γ C : ℝ) (i : ConnectedKSetInstance) :
    maxConnectedKSetLogRankMaxDegreeDec γ C (BitstringEncoding.bitEncode i) = true ↔
      i.WellFormed ∧ i.MaxDegreeLe γ C ∧ i.Feasible := by
  simp [maxConnectedKSetLogRankMaxDegreeDec]

/-- **Edges of the complete graph.** The pairs $(u, v)$ with $u < v < n$, each unordered pair of
distinct genes once. -/
def completeEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).filter fun e => e.1 < e.2

theorem mem_completeEdges {n : ℕ} {e : ℕ × ℕ} : e ∈ completeEdges n ↔ e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨a, b⟩ := e
  simp only [completeEdges, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

theorem graph_completeEdges (i : KSetInstance) :
    ConnectedKSetInstance.graph (completeEdges i.numGenes, i) = ⊤ := by
  ext u v
  simp only [ConnectedKSetInstance.graph, SimpleGraph.fromRel_adj, mem_completeEdges,
    SimpleGraph.top_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
    · exact Or.inl ⟨h', v.isLt⟩
    · exact Or.inr ⟨h', u.isLt⟩

theorem wellFormed_completeEdges_iff (i : KSetInstance) :
    ConnectedKSetInstance.WellFormed (completeEdges i.numGenes, i) ↔ i.WellFormed := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, fun e he => ?_⟩⟩
  · exact ((List.nodup_range).product (List.nodup_range)).filter _
  · dsimp only at he ⊢
    rw [mem_completeEdges] at he
    refine ⟨by omega, he.2, by omega, fun h' => ?_⟩
    rw [mem_completeEdges] at h'
    omega

/-- **The complete-graph instance of a max $k$-set log-rank instance.** For a max $k$-set
log-rank instance $i$ with $n$ genes and size $k \ge 1$, the max connected $k$-set log-rank
instance with the complete interaction graph on the $n$ genes (`completeEdges`) has the same
answer: on encoded instances the two decision problems agree. For $k = 0$ they can differ: no
set is connected, while the empty set has score $0$.

Source: Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148),
Section 2.1: if $I$ is the complete graph, the max connected $k$-set log-rank problem is the max
$k$-set log-rank problem. -/
theorem maxConnectedKSetLogRankDec_completeEdges (i : KSetInstance) (hk : 0 < i.size) :
    maxConnectedKSetLogRankDec (BitstringEncoding.bitEncode (completeEdges i.numGenes, i)) =
      maxKSetLogRankDec (BitstringEncoding.bitEncode i) := by
  rw [Bool.eq_iff_iff, maxConnectedKSetLogRankDec_bitEncode, maxKSetLogRankDec_bitEncode,
    wellFormed_completeEdges_iff]
  refine and_congr_right fun _ => ?_
  simp only [ConnectedKSetInstance.Feasible, graph_completeEdges]
  exact connectedKSetAtLeast_top_iff _ _ hk _

end Decision

end Domains.Biology.CancerGenomics.ConnectedKSetLogRank
