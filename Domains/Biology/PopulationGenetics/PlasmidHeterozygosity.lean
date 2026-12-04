/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeBinarySplitting
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.Distributions.PolyaUrn

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Data.Nat.Choose.HockeyStickConvolution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Copy-number threshold for rescue by plasmid heterozygosity

A bacterial cell carries `n` copies of a plasmid, `i ∈ {0, …, n}` of which carry a mutant
allele (the cell's *type*). A type-`i` cell divides at rate `λ_i = 1 + s_i` and dies at rate `1`.
Before dividing it replicates its plasmids to `2n` copies, with `M` mutant ones, and the two
daughters receive `n` copies each, drawn uniformly at random: the first daughter receives `j`
mutant copies with the hypergeometric probability `C(M, j) C(2n - M, n - j) / C(2n, n)` and the
second the other `M - j`. Under *regular replication* every copy is duplicated once (`M = 2i`);
under *random replication* the copies to be duplicated are drawn one at a time uniformly from the
current pool, a Pólya urn from `i` mutant copies among `n` to `2n` copies
(`ProbabilityTheory.polyaUrnReal`). Under the *dominant* fitness function both homozygotes
(`i = 0` or `i = n`) have `s_i = s_min < 0` and every heterozygote `s_i = s_max > 0`.

Only whether a lineage dies out matters here, so we follow the generations of cells: a type-`i`
cell divides before dying with probability `ρ_i = (1 + s_i) / (2 + s_i)` (`divisionProb`; it is
the probability that an exponential division clock of rate `1 + s_i` rings before one of rate
`1`, `prod_expMeasure_real_lt_eq_divisionProb`), and then has two daughters. This is a multitype
Galton–Watson process with binary splitting (`offspring`), with extinction probabilities `Q_i`
(`extinctionProbability`).

## Main definitions

* `divisionProb`, `dominantFitness`, `Replication`, `replicationLaw`, `segregationPair`,
  `pairLaw`, `offspring`, `extinctionProbability`: the model.
* `mutantReplication`, `establishmentProb`: the establishment probability of a mutation arising
  in a wild-type cell, `1 - Q_1` under regular replication and Eq. (5) of Dewan and Uecker under
  random replication.
* `threshold`: `2 / (2n - 3)` and `4n / (2n² - 3n - 1)`.
* `rescueProb`: the rescue probability of a declining wild-type population.

## Main result

* `copyNumberThreshold_rescue`: Dewan and Uecker (2025), Theorems 1 and 2 and Eq. (6), with the
  long-run composition of the heterozygotes (Theorem 2) stated for mean numbers of cells.

## References

* I. Dewan, H. Uecker, *Evolutionary rescue of bacterial populations by heterozygosity on
  multicopy plasmids*, J. Math. Biol. 90 (2025), article 26, doi:10.1007/s00285-025-02182-4.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open MathlibExt.Probability.MultitypeGaltonWatson ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.PlasmidHeterozygosity

/-! ### The model -/

/-- The probability `ρ = (1 + s) / (2 + s)` that a cell with division rate `1 + s > 0` and death
rate `1` divides before it dies (`prod_expMeasure_real_lt_eq_divisionProb`). -/
noncomputable def divisionProb (s : ℝ) : ℝ := (1 + s) / (2 + s)

-- Competing clocks: for `s > -1`, an exponential clock of rate `1 + s` rings before an
-- independent one of rate `1` with probability `divisionProb s`.
theorem prod_expMeasure_real_lt_eq_divisionProb {s : ℝ} (hs : -1 < s) :
    ((expMeasure (1 + s)).prod (expMeasure 1)).real {p : ℝ × ℝ | p.1 < p.2} =
      divisionProb s := by
  rw [prod_expMeasure_real_lt (by linarith) one_pos, divisionProb]
  ring_nf

/-- The *dominant* fitness function: `s_i = s_min` for the homozygous types `i = 0` and `i = n`,
and `s_i = s_max` for every heterozygous type `0 < i < n`. -/
noncomputable def dominantFitness (n : ℕ) (smin smax : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = n then smin else smax

/-- The two models of plasmid replication. -/
inductive Replication
  /-- Every plasmid copy is duplicated once. -/
  | regular
  /-- The copies to be duplicated are drawn one at a time uniformly from the current pool. -/
  | random

/-- The law of the number `m` of mutant copies among the `2n` copies after replication in a
cell with `i` mutant copies among `n`: `m = 2i` under regular replication, and the Pólya urn
law `polyaUrnReal i (n - i) n m` (from `i` mutant and `n - i` wild-type copies, `n` draws) under
random replication. -/
noncomputable def replicationLaw (n : ℕ) : Replication → ℕ → ℕ → ℝ
  | .regular, i, m => if m = 2 * i then 1 else 0
  | .random, i, m => polyaUrnReal i (n - i) n m

/-- The probability that the two daughters of a dividing cell receive `j` and `k` mutant copies,
in this order, when replication yields `m` mutant copies among `2n` with probability `R m`: the
first daughter receives `n` of the `2n` copies, drawn uniformly at random, and the second the
others, so this is `R (j + k)` times the hypergeometric probability
`C(j + k, j) C(2n - j - k, n - j) / C(2n, n)`. -/
noncomputable def segregationPair (n : ℕ) (R : ℕ → ℝ) (j k : Fin (n + 1)) : ℝ :=
  R ((j : ℕ) + k) * hypergeometricReal (2 * n) ((j : ℕ) + k) n j

/-- The law of the types of the two daughters of a dividing type-`i` cell under replication
scheme `r`. -/
noncomputable def pairLaw (n : ℕ) (r : Replication) (i j k : Fin (n + 1)) : ℝ :=
  segregationPair n (replicationLaw n r i) j k

/-- The division probability `ρ_i` of a type-`i` cell under the dominant fitness function. -/
noncomputable def splitProb (n : ℕ) (smin smax : ℝ) (i : Fin (n + 1)) : ℝ :=
  divisionProb (dominantFitness n smin smax i)

/-- The offspring laws of the plasmid model in discrete generations: a type-`i` cell has no
daughter with probability `1 - ρ_i` and two daughters, of types `j` and `k`, with probability
`ρ_i * pairLaw n r i j k`. -/
noncomputable def offspring (n : ℕ) (r : Replication) (smin smax : ℝ) :
    Fin (n + 1) → Measure (Fin (n + 1) → ℕ) :=
  binaryOffspring (splitProb n smin smax) (pairLaw n r)

/-- The extinction probability `Q_i` of the lineage of one type-`i` cell. -/
noncomputable def extinctionProbability (n : ℕ) (r : Replication) (smin smax : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  extinctionProb (offspring n r smin smax) i

/-- Random replication in the cell where a mutation arises: the probability that a wild-type
cell (`n` wild-type copies) ends up with `m` mutant copies among `2n` when exactly one of its `n`
replications, the `(ℓ + 1)`-th with `ℓ` uniform on `{0, …, n - 1}`, yields a mutant copy, after
which the urn goes on from one mutant copy among `n + ℓ + 1` to `2n` copies. Dewan and Uecker
(2025, Appendix A) obtain this law as the limit for small mutation rates; it is
`(2n + (n - 1) m) / (n m (m + 1)) · C(n, m) / C(2n - 1, m)` for `1 ≤ m ≤ n`, the replication
factor of their Eq. (5) (`mutantReplication_eq`). -/
noncomputable def mutantReplication (n m : ℕ) : ℝ :=
  (∑ l ∈ range n, polyaUrnReal 1 (n + l) (n - l - 1) m) / n

/-- The establishment probability `P_est` of a mutation arising at a division of a wild-type
cell: `1 - Q_1` under regular replication (Dewan and Uecker 2025, Eq. (4)), and under random
replication `1 - ∑_{j,k} P(j, k) Q_j Q_k` (their Eq. (5)), where `P(j, k)` is the probability
that the daughters receive `j` and `k` mutant copies when the mutant copy arises during
replication (`mutantReplication`) and is replicated and segregated in the same generation. -/
noncomputable def establishmentProb (n : ℕ) : Replication → ℝ → ℝ → ℝ
  | .regular, smin, smax => 1 - extinctionProbability n .regular smin smax 1
  | .random, smin, smax => 1 - ∑ j, ∑ k, segregationPair n (mutantReplication n) j k *
      (extinctionProbability n .random smin smax j * extinctionProbability n .random smin smax k)

/-- The thresholds on `s_max`: `2 / (2n - 3)` for regular and `4n / (2n² - 3n - 1)` for random
replication. -/
noncomputable def threshold (n : ℕ) : Replication → ℝ
  | .regular => 2 / (2 * n - 3)
  | .random => 4 * n / (2 * n ^ 2 - 3 * n - 1)

/-- The rescue probability `1 - exp (-Λ)` of a homozygous wild-type population of initial size
`N0` declining at rate `|s_min|`, with per-copy mutation rate `u` and establishment probability
`P_est`, where `Λ = ∫₀^∞ u n P_est λ_0 N(t) dt` with `λ_0 = 1 + s_min` and
`N(t) = N0 e^{s_min t}`. Dewan and Uecker (2025, Eq. (6)) treat the successful mutations as a
Poisson process of intensity `u n P_est λ_0 N(t)` and obtain the rescue probability as the
probability `1 - exp (-Λ)` that it has a point. -/
noncomputable def rescueProb (u : ℝ) (n : ℕ) (N0 smin Pest : ℝ) : ℝ :=
  1 - Real.exp (-∫ t in Set.Ioi 0, u * n * Pest * ((1 + smin) * (N0 * Real.exp (smin * t))))

/-! ### Segregation -/

private lemma sum_fin_fin (n : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), g j k =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), g j k := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ range (n + 1), g j k)]
  exact Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (g j) (n + 1)

private lemma hypergeometricReal_eq_zero_of_lt {n m j : ℕ} (hj : j ≤ n) (hm : m < j) :
    hypergeometricReal (2 * n) m n j = 0 := by
  rw [hypergeometricReal_of_le hj, Nat.choose_eq_zero_of_lt hm]
  simp

private lemma hypergeometricReal_eq_zero_of_gt {n m j : ℕ} (hj : j ≤ n) (hm : j + n < m)
    (hm2 : m ≤ 2 * n) : hypergeometricReal (2 * n) m n j = 0 := by
  rw [hypergeometricReal_of_le hj, Nat.choose_eq_zero_of_lt (by omega : 2 * n - m < n - j)]
  simp

-- Reindexing the pairs `(j, k)` by `m = j + k`.
theorem sum_segregationPair_mul (n : ℕ) (R : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), segregationPair n R j k * f j k =
      ∑ m ∈ range (2 * n + 1), R m *
        ∑ j ∈ range (n + 1), hypergeometricReal (2 * n) m n j * f j (m - j) := by
  simp only [segregationPair]
  rw [sum_fin_fin n (fun j k => R (j + k) * hypergeometricReal (2 * n) (j + k) n j * f j k)]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hsub : Ico j (j + n + 1) ⊆ range (2 * n + 1) := fun m hm => by
    simp only [mem_Ico] at hm; simp only [mem_range]; omega
  rw [← Finset.sum_subset hsub fun m hm hm' => ?_, Finset.sum_Ico_eq_sum_range,
    show j + n + 1 - j = n + 1 by omega]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel_left]
    ring
  · simp only [mem_Ico, not_and_or, not_le, not_lt] at hm'
    simp only [mem_range] at hm
    rcases hm' with h | h
    · rw [hypergeometricReal_eq_zero_of_lt hjn h]; ring
    · rw [hypergeometricReal_eq_zero_of_gt hjn (by omega) (by omega)]; ring

-- The pair law has total mass `∑_{m ≤ 2n} R m`.
theorem sum_segregationPair (n : ℕ) (R : ℕ → ℝ) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), segregationPair n R j k =
      ∑ m ∈ range (2 * n + 1), R m := by
  have h := sum_segregationPair_mul n R (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [sum_hypergeometricReal (Nat.lt_succ_iff.1 (mem_range.1 hm)) (by omega), mul_one]

-- The first daughter's mean heterozygosity `E[j (n - j)]`.
theorem sum_segregationPair_mul_fst {n : ℕ} (hn : 1 ≤ n) (R : ℕ → ℝ) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), segregationPair n R j k * ((j : ℝ) * ((n : ℝ) - j)) =
      ((n : ℝ) - 1) / (2 * (2 * n - 1)) *
        ∑ m ∈ range (2 * n + 1), R m * ((m : ℝ) * (2 * n - m)) := by
  rw [sum_segregationPair_mul n R (fun j _ => (j : ℝ) * ((n : ℝ) - j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm2 : m ≤ 2 * n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have h := sum_mul_sub_mul_hypergeometricReal (by omega : 1 < 2 * n) hm2 (by omega : n ≤ 2 * n)
  have e : ∑ j ∈ range (n + 1), hypergeometricReal (2 * n) m n j * ((j : ℝ) * ((n : ℝ) - j)) =
      ∑ j ∈ range (n + 1), (j : ℝ) * ((n : ℝ) - j) * hypergeometricReal (2 * n) m n j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e, h]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp

-- The second daughter has the same mean heterozygosity.
theorem sum_segregationPair_mul_snd {n : ℕ} (hn : 1 ≤ n) (R : ℕ → ℝ) :
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), segregationPair n R j k * ((k : ℝ) * ((n : ℝ) - k)) =
      ((n : ℝ) - 1) / (2 * (2 * n - 1)) *
        ∑ m ∈ range (2 * n + 1), R m * ((m : ℝ) * (2 * n - m)) := by
  rw [← sum_segregationPair_mul_fst hn R, sum_segregationPair_mul n R
      (fun _ k => (k : ℝ) * ((n : ℝ) - k)),
    sum_segregationPair_mul n R (fun j _ => (j : ℝ) * ((n : ℝ) - j))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm2 : m ≤ 2 * n := Nat.lt_succ_iff.1 (mem_range.1 hm)
  congr 1
  -- the difference is `m (n - m) + (2m - 2n) E[j] = 0`
  have hmean := sum_mul_hypergeometricReal (by omega : 0 < 2 * n) hm2 (by omega : n ≤ 2 * n)
  have hmass := sum_hypergeometricReal hm2 (by omega : n ≤ 2 * n)
  have hterm : ∀ j ∈ range (n + 1), hypergeometricReal (2 * n) m n j *
      (((m - j : ℕ) : ℝ) * ((n : ℝ) - ((m - j : ℕ) : ℝ))) =
      hypergeometricReal (2 * n) m n j * ((j : ℝ) * ((n : ℝ) - j)) +
        ((m : ℝ) * ((n : ℝ) - m) * hypergeometricReal (2 * n) m n j +
          (2 * (m : ℝ) - 2 * n) * ((j : ℝ) * hypergeometricReal (2 * n) m n j)) := by
    intro j hj
    rcases le_or_gt j m with hjm | hjm
    · rw [Nat.cast_sub hjm]; ring
    · rw [hypergeometricReal_eq_zero_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hj)) hjm]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hmass, hmean]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  field_simp
  ring

/-! ### Replication -/

/-- The eigenvalue `χ` of the mean heterozygosity under segregation: `2(n - 1)/(2n - 1)` under
regular and `(n - 1)(2n + 1)/((n + 1)(2n - 1))` under random replication. A daughter of a type-`i`
cell has mean heterozygosity `E[j (n - j)] = χ i (n - i)` (`sum_pairLaw_mul_fst`,
`sum_pairLaw_mul_snd`). -/
noncomputable def segregationEigenvalue (n : ℕ) : Replication → ℝ
  | .regular => 2 * (n - 1) / (2 * n - 1)
  | .random => (n - 1) * (2 * n + 1) / ((n + 1) * (2 * n - 1))

theorem replicationLaw_nonneg (n : ℕ) (r : Replication) (i m : ℕ) :
    0 ≤ replicationLaw n r i m := by
  cases r
  · simp only [replicationLaw]; split_ifs <;> norm_num
  · exact polyaUrnReal_nonneg _ _ _ _

private lemma sum_polya_range {n i : ℕ} (hi : i ≤ n) (g : ℕ → ℝ) :
    ∑ m ∈ range (2 * n + 1), polyaUrnReal i (n - i) n m * g m =
      ∑ m ∈ range (i + n + 1), polyaUrnReal i (n - i) n m * g m := by
  refine (Finset.sum_subset (fun m hm => by simp only [mem_range] at hm ⊢; omega)
    fun m _ hm' => ?_).symm
  simp only [mem_range, not_lt] at hm'
  rw [polyaUrnReal_eq_zero_of_lt (by omega), zero_mul]

theorem sum_replicationLaw {n : ℕ} (hn : 1 ≤ n) (r : Replication) {i : ℕ} (hi : i ≤ n) :
    ∑ m ∈ range (2 * n + 1), replicationLaw n r i m = 1 := by
  cases r
  · simp only [replicationLaw]
    rw [Finset.sum_ite_eq' (range (2 * n + 1)) (2 * i) (fun _ => (1 : ℝ)),
      ite_eq_left (mem_range.2 (by omega))]
  · simp only [replicationLaw]
    have h := sum_polya_range hi (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact sum_polyaUrnReal (by omega) n

-- The mean of `m (2n - m)` after replication.
private lemma sum_replicationLaw_mul {n : ℕ} (hn : 1 ≤ n) (r : Replication) {i : ℕ}
    (hi : i ≤ n) :
    ((n : ℝ) - 1) / (2 * (2 * n - 1)) *
        ∑ m ∈ range (2 * n + 1), replicationLaw n r i m * ((m : ℝ) * (2 * n - m)) =
      segregationEigenvalue n r * ((i : ℝ) * ((n : ℝ) - i)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have h2 : (n : ℝ) ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  cases r
  · simp only [replicationLaw, ite_mul, one_mul, zero_mul, segregationEigenvalue]
    rw [Finset.sum_ite_eq' (range (2 * n + 1)) (2 * i), ite_eq_left (mem_range.2 (by omega))]
    push_cast
    field_simp
  · simp only [replicationLaw, segregationEigenvalue]
    rw [sum_polya_range hi]
    have h := sum_mul_sub_mul_polyaUrnReal (b := i) (w := n - i) (by omega) n
    have e : i + (n - i) = n := Nat.add_sub_cancel' hi
    rw [e] at h
    have e2 : ∑ m ∈ range (i + n + 1), polyaUrnReal i (n - i) n m * ((m : ℝ) * (2 * n - m)) =
        ∑ k ∈ range (i + n + 1), (k : ℝ) * ((n + n : ℕ) - k) * polyaUrnReal i (n - i) n k :=
      Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [e2, h]
    rw [Nat.cast_sub hi]
    push_cast
    field_simp
    ring

-- The pair law of every type is a probability law.
theorem sum_pairLaw {n : ℕ} (hn : 1 ≤ n) (r : Replication) (i : Fin (n + 1)) :
    ∑ j, ∑ k, pairLaw n r i j k = 1 := by
  simp only [pairLaw]
  rw [sum_segregationPair, sum_replicationLaw hn r (Nat.lt_succ_iff.1 i.2)]

-- The first daughter of a type-`i` cell has mean heterozygosity `χ i (n - i)`.
theorem sum_pairLaw_mul_fst {n : ℕ} (hn : 1 ≤ n) (r : Replication) (i : Fin (n + 1)) :
    ∑ j, ∑ k, pairLaw n r i j k * ((j : ℝ) * ((n : ℝ) - j)) =
      segregationEigenvalue n r * ((i : ℝ) * ((n : ℝ) - i)) := by
  simp only [pairLaw]
  rw [sum_segregationPair_mul_fst hn, sum_replicationLaw_mul hn r (Nat.lt_succ_iff.1 i.2)]

-- The second daughter of a type-`i` cell has mean heterozygosity `χ i (n - i)`.
theorem sum_pairLaw_mul_snd {n : ℕ} (hn : 1 ≤ n) (r : Replication) (i : Fin (n + 1)) :
    ∑ j, ∑ k, pairLaw n r i j k * ((k : ℝ) * ((n : ℝ) - k)) =
      segregationEigenvalue n r * ((i : ℝ) * ((n : ℝ) - i)) := by
  simp only [pairLaw]
  rw [sum_segregationPair_mul_snd hn, sum_replicationLaw_mul hn r (Nat.lt_succ_iff.1 i.2)]

theorem pairLaw_nonneg (n : ℕ) (r : Replication) (i j k : Fin (n + 1)) :
    0 ≤ pairLaw n r i j k :=
  mul_nonneg (replicationLaw_nonneg _ _ _ _) (hypergeometricReal_nonneg _ _ _ _)

-- A heterozygous cell can have two daughters of its own type.
theorem pairLaw_self_pos {n : ℕ} (r : Replication) {i : Fin (n + 1)} (h0 : 0 < (i : ℕ))
    (h1 : (i : ℕ) < n) : 0 < pairLaw n r i i i := by
  have hhyp : 0 < hypergeometricReal (2 * n) ((i : ℕ) + i) n i := by
    rw [hypergeometricReal_of_le h1.le]
    have : 0 < ((i : ℕ) + i).choose i := Nat.choose_pos (by omega)
    have : 0 < (2 * n - ((i : ℕ) + i)).choose (n - i) := Nat.choose_pos (by omega)
    have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    positivity
  refine mul_pos ?_ hhyp
  cases r
  · simp only [replicationLaw]
    rw [ite_eq_left (by omega)]
    exact zero_lt_one
  · exact polyaUrnReal_pos (by omega) (by omega) n _ (by omega) (by omega)

-- A homozygous cell has only daughters of its own type.
theorem pairLaw_hom {n : ℕ} (hn : 1 ≤ n) (r : Replication) {i : Fin (n + 1)}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) = n) (j k : Fin (n + 1)) :
    pairLaw n r i j k = if j = i ∧ k = i then 1 else 0 := by
  have hR : ∀ m, replicationLaw n r i m = if m = 2 * i then 1 else 0 := by
    intro m
    cases r
    · rfl
    · simp only [replicationLaw]
      rcases hi with h | h
      · rw [h, Nat.sub_zero, polyaUrnReal_zero_left hn]
      · rw [h, Nat.sub_self, polyaUrnReal_zero_right hn]; congr 1; simp; omega
  simp only [pairLaw, segregationPair, hR]
  have hj := j.2
  have hk := k.2
  by_cases hjk : j = i ∧ k = i
  · rw [ite_eq_left hjk, ite_eq_left (by rw [hjk.1, hjk.2]; ring), one_mul,
      hypergeometricReal_of_le (by omega)]
    obtain ⟨rfl, rfl⟩ := hjk
    rcases hi with h | h
    · rw [h]; have : 0 < (2 * n).choose n := Nat.choose_pos (by omega); field_simp; simp
    · rw [h, show n + n = 2 * n by ring, Nat.sub_self, Nat.sub_self]
      have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
      field_simp
      simp
  · rw [ite_eq_right hjk, ite_eq_right, zero_mul]
    intro hsum
    apply hjk
    rcases hi with h | h
    · rw [h] at hsum; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rw [h] at hsum; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma sum_pairLaw_hom_mul {n : ℕ} (hn : 1 ≤ n) (r : Replication) {i : Fin (n + 1)}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) = n) (g : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ j, ∑ k, pairLaw n r i j k * g j k = g i i := by
  simp_rw [pairLaw_hom hn r hi]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj])
    (by simp), Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-! ### The branching process -/

theorem divisionProb_nonneg {s : ℝ} (hs : -1 ≤ s) : 0 ≤ divisionProb s :=
  div_nonneg (by linarith) (by linarith)

theorem divisionProb_le_one {s : ℝ} (hs : -1 ≤ s) : divisionProb s ≤ 1 :=
  (div_le_one (by linarith)).2 (by linarith)

theorem isBinarySplitting {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 ≤ smax) (r : Replication) :
    IsBinarySplitting (splitProb n smin smax) (pairLaw n r) where
  rho_nonneg i := by
    simp only [splitProb, dominantFitness]
    split_ifs
    · exact divisionProb_nonneg hmin
    · exact divisionProb_nonneg hmax
  rho_le_one i := by
    simp only [splitProb, dominantFitness]
    split_ifs
    · exact divisionProb_le_one hmin
    · exact divisionProb_le_one hmax
  pair_nonneg := pairLaw_nonneg n r
  sum_pair := sum_pairLaw hn r

private lemma splitProb_hom {n : ℕ} {smin smax : ℝ} {i : Fin (n + 1)}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) = n) : splitProb n smin smax i = divisionProb smin := by
  simp only [splitProb, dominantFitness, ite_eq_left hi]

private lemma splitProb_het {n : ℕ} {smin smax : ℝ} {i : Fin (n + 1)} (h0 : 0 < (i : ℕ))
    (h1 : (i : ℕ) < n) : splitProb n smin smax i = divisionProb smax := by
  simp only [splitProb, dominantFitness, ite_eq_right (by omega : ¬((i : ℕ) = 0 ∨ (i : ℕ) = n))]

-- The mean heterozygosity of the two daughters of a type-`i` cell: `2 ρ_i χ i (n - i)`.
private lemma binaryMean_heterozygosity {n : ℕ} (hn : 1 ≤ n) (r : Replication) (smin smax : ℝ)
    (i : Fin (n + 1)) :
    binaryMean (splitProb n smin smax) (pairLaw n r) (fun j => (j : ℝ) * ((n : ℝ) - j)) i =
      2 * splitProb n smin smax i * segregationEigenvalue n r * ((i : ℝ) * ((n : ℝ) - i)) := by
  rw [binaryMean]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum_pairLaw_mul_fst hn, sum_pairLaw_mul_snd hn]
  ring

-- Homozygous lineages die out: for `n ≥ 1`, `-1 ≤ s_min < 0` and `s_max ≥ -1`, the lineage of
-- a homozygous cell (`i = 0` or `i = n`) dies out almost surely.
theorem extinctionProbability_hom {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmin0 : smin < 0) (hmax : -1 ≤ smax) (r : Replication) {i : Fin (n + 1)}
    (hi : (i : ℕ) = 0 ∨ (i : ℕ) = n) : extinctionProbability n r smin smax i = 1 := by
  have hB := isBinarySplitting hn hmin hmax r
  set v : Fin (n + 1) → ℝ := fun j => if (j : ℕ) = 0 ∨ (j : ℕ) = n then 1 else 0 with hv
  have hvpos : ∀ j, 0 < v j → ((j : ℕ) = 0 ∨ (j : ℕ) = n) := by
    intro j hj
    by_contra h
    simp only [hv, ite_eq_right h, lt_irrefl] at hj
  have hρ : divisionProb smin < 1 / 2 := by
    rw [divisionProb, div_lt_iff₀ (by linarith)]; linarith
  have hmean : ∀ j, 0 < v j → binaryMean (splitProb n smin smax) (pairLaw n r) v j < v j := by
    intro j hj
    have hjh := hvpos j hj
    rw [binaryMean, sum_pairLaw_hom_mul hn r hjh (fun a b => v a + v b), splitProb_hom hjh]
    have : v j = 1 := by simp only [hv, ite_eq_left hjh]
    rw [this]
    linarith
  refine extinctionProb_eq_one_of_binaryMean_le hB (v := v) (fun j => by
      simp only [hv]; split_ifs <;> norm_num) (fun j hj => (hmean j hj).le)
    (fun j hj => Or.inl (hmean j hj)) (fun j a b hj hpos => ?_) i
    (by simp only [hv, ite_eq_left hi]; norm_num)
  have hK : pairLaw n r j a b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  rw [pairLaw_hom hn r (hvpos j hj)] at hK
  have hab : a = j ∧ b = j := by by_contra h; exact hK (ite_eq_right h)
  obtain ⟨rfl, rfl⟩ := hab
  exact ⟨fun h => absurd h hj.ne', fun h => absurd h hj.ne'⟩

-- Below the threshold every lineage dies out: if `2 ρ_het χ ≤ 1`, then `Q_i = 1` for every `i`.
theorem extinctionProbability_eq_one {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmin0 : smin < 0) (hmax : -1 < smax) (r : Replication)
    (hsub : 2 * divisionProb smax * segregationEigenvalue n r ≤ 1) (i : Fin (n + 1)) :
    extinctionProbability n r smin smax i = 1 := by
  by_cases hi : (i : ℕ) = 0 ∨ (i : ℕ) = n
  · exact extinctionProbability_hom hn hmin hmin0 hmax.le r hi
  have hB := isBinarySplitting hn hmin hmax.le r
  set v : Fin (n + 1) → ℝ := fun j => (j : ℝ) * ((n : ℝ) - j) with hv
  have hv0 : ∀ j : Fin (n + 1), 0 ≤ v j := fun j => by
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hvpos : ∀ j : Fin (n + 1), 0 < v j → 0 < (j : ℕ) ∧ (j : ℕ) < n := by
    intro j hj
    have hjn := Nat.lt_succ_iff.1 j.2
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, lt_of_le_of_ne hjn fun h => ?_⟩
    · simp only [hv, h, Nat.cast_zero, zero_mul, lt_irrefl] at hj
    · simp only [hv, h, sub_self, mul_zero, lt_irrefl] at hj
  have hvzero : ∀ j : Fin (n + 1), v j = 0 → ((j : ℕ) = 0 ∨ (j : ℕ) = n) := by
    intro j hj
    have hjn := Nat.lt_succ_iff.1 j.2
    rcases mul_eq_zero.1 hj with h | h
    · left; exact_mod_cast h
    · right; have : (j : ℝ) = n := by linarith
      exact_mod_cast this
  have hρ : 0 < divisionProb smax := div_pos (by linarith) (by linarith)
  refine extinctionProb_eq_one_of_binaryMean_le hB (v := v) hv0 (fun j hj => ?_)
    (fun j hj => Or.inr ?_) (fun j a b hj _ => ⟨fun ha => ?_, fun hb => ?_⟩) i ?_
  · obtain ⟨h0, h1⟩ := hvpos j hj
    rw [binaryMean_heterozygosity hn r, splitProb_het h0 h1]
    calc 2 * divisionProb smax * segregationEigenvalue n r * ((j : ℝ) * ((n : ℝ) - j))
        ≤ 1 * ((j : ℝ) * ((n : ℝ) - j)) := mul_le_mul_of_nonneg_right hsub (hv0 j)
      _ = v j := one_mul _
  · obtain ⟨h0, h1⟩ := hvpos j hj
    rw [splitProb_het h0 h1]
    exact mul_pos hρ (pairLaw_self_pos r h0 h1)
  · exact extinctionProbability_hom hn hmin hmin0 hmax.le r (hvzero a ha)
  · exact extinctionProbability_hom hn hmin hmin0 hmax.le r (hvzero b hb)
  · push Not at hi
    have hin := Nat.lt_succ_iff.1 i.2
    have h1 : (i : ℝ) < n := by exact_mod_cast lt_of_le_of_ne hin hi.2
    have h0 : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi.1
    exact mul_pos h0 (by linarith)

-- Above the threshold every heterozygous lineage survives with positive probability: if
-- `2 ρ_het χ > 1`, then `Q_i < 1` for every `0 < i < n`.
theorem extinctionProbability_lt_one {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 < smax) (r : Replication)
    (hsup : 1 < 2 * divisionProb smax * segregationEigenvalue n r) {i : Fin (n + 1)}
    (h0 : 0 < (i : ℕ)) (h1 : (i : ℕ) < n) : extinctionProbability n r smin smax i < 1 := by
  have hB := isBinarySplitting hn hmin hmax.le r
  set v : Fin (n + 1) → ℝ := fun j => (j : ℝ) * ((n : ℝ) - j) with hv
  have hv0 : ∀ j : Fin (n + 1), 0 ≤ v j := fun j => by
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine extinctionProb_lt_one_of_le_binaryMean hB (v := v) hv0 hsup (fun j => ?_) i ?_
  · rw [binaryMean_heterozygosity hn r]
    by_cases hj : (j : ℕ) = 0 ∨ (j : ℕ) = n
    · have : v j = 0 := by
        rcases hj with h | h
        · simp only [hv, h, Nat.cast_zero, zero_mul]
        · simp only [hv, h, sub_self, mul_zero]
      rw [this, mul_zero]
      simp only [hv] at this
      rw [this, mul_zero]
    · push Not at hj
      rw [splitProb_het (Nat.pos_of_ne_zero hj.1)
        (lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) hj.2)]
  · have h1' : (i : ℝ) < n := by exact_mod_cast h1
    have h0' : (0 : ℝ) < i := by exact_mod_cast h0
    exact mul_pos h0' (by linarith)

/-! ### The thresholds -/

-- `2 ρ_het χ > 1` is the threshold condition `s_max > 2 / (2n - 3)`, resp.
-- `s_max > 4n / (2n² - 3n - 1)`, for `n ≥ 2`.
theorem one_lt_iff_threshold_lt {n : ℕ} (hn : 2 ≤ n) (r : Replication) {s : ℝ} (hs : -1 < s) :
    1 < 2 * divisionProb s * segregationEigenvalue n r ↔ threshold n r < s := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 + s := by linarith
  cases r
  · have hden : (0 : ℝ) < 2 * n - 3 := by linarith
    have key : 2 * divisionProb s * segregationEigenvalue n .regular - 1 =
        (s * (2 * n - 3) - 2) / ((2 + s) * (2 * n - 1)) := by
      rw [divisionProb, segregationEigenvalue]
      have : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      have : 2 + s ≠ 0 := hd.ne'
      field_simp
      ring
    rw [← sub_pos, key, div_pos_iff_of_pos_right (by nlinarith), sub_pos, threshold,
      div_lt_iff₀ hden]
  · have hden : (0 : ℝ) < 2 * n ^ 2 - 3 * n - 1 := by nlinarith
    have key : 2 * divisionProb s * segregationEigenvalue n .random - 1 =
        (s * (2 * n ^ 2 - 3 * n - 1) - 4 * n) / ((2 + s) * (n + 1) * (2 * n - 1)) := by
      rw [divisionProb, segregationEigenvalue]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [← sub_pos, key, div_pos_iff_of_pos_right (by
      have : (0 : ℝ) < (n + 1) * (2 * n - 1) := by nlinarith
      nlinarith), sub_pos, threshold, div_lt_iff₀ hden]

-- The thresholds at `n = 2`.
theorem threshold_two_regular : threshold 2 .regular = 2 := by norm_num [threshold]

theorem threshold_two_random : threshold 2 .random = 8 := by norm_num [threshold]

-- Both thresholds decrease strictly in `n ≥ 2`.
theorem threshold_succ_lt {n : ℕ} (hn : 2 ≤ n) (r : Replication) :
    threshold (n + 1) r < threshold n r := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  cases r
  · simp only [threshold]
    push_cast
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · simp only [threshold]
    push_cast
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith

-- Both thresholds tend to `0` as `n → ∞`.
theorem tendsto_threshold (r : Replication) :
    Tendsto (fun n : ℕ => threshold n r) atTop (𝓝 0) := by
  cases r
  · refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat 2)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [threshold]
      exact div_nonneg (by norm_num) (by linarith)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [threshold]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
  · refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat 4)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [threshold]
      exact div_nonneg (by positivity) (by nlinarith)
    · filter_upwards [eventually_ge_atTop 4] with n hn
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [threshold]
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith

/-! ### The establishment and rescue probabilities -/

private lemma sum_range_polya {b w t M : ℕ} (h : b + t + 1 ≤ M) (g : ℕ → ℝ) :
    ∑ m ∈ range M, polyaUrnReal b w t m * g m =
      ∑ m ∈ range (b + t + 1), polyaUrnReal b w t m * g m := by
  refine (Finset.sum_subset (fun m hm => by simp only [mem_range] at hm ⊢; omega)
    fun m _ hm' => ?_).symm
  simp only [mem_range, not_lt] at hm'
  rw [polyaUrnReal_eq_zero_of_lt (by omega), zero_mul]

theorem mutantReplication_nonneg (n m : ℕ) : 0 ≤ mutantReplication n m :=
  div_nonneg (Finset.sum_nonneg fun _ _ => polyaUrnReal_nonneg _ _ _ _) (Nat.cast_nonneg _)

-- The replication law of the mutant cell is a probability law on `{0, …, 2n}`.
theorem sum_mutantReplication {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ range (2 * n + 1), mutantReplication n m = 1 := by
  simp only [mutantReplication, ← Finset.sum_div]
  rw [Finset.sum_comm, div_eq_one_iff_eq (by exact_mod_cast (by omega : n ≠ 0))]
  rw [show (n : ℝ) = ∑ _l ∈ range n, (1 : ℝ) by simp]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l < n := mem_range.1 hl
  have h := sum_range_polya (b := 1) (w := n + l) (t := n - l - 1) (M := 2 * n + 1)
    (by omega) (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_polyaUrnReal (by omega)]

-- The mutant copy stays alone with positive probability.
theorem mutantReplication_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mutantReplication n 1 := by
  refine div_pos ?_ (by exact_mod_cast hn)
  have hmem : n - 1 ∈ range n := mem_range.2 (by omega)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => polyaUrnReal_nonneg _ _ _ _) hmem)
  rw [show n - (n - 1) - 1 = 0 by omega, polyaUrnReal_zero, ite_eq_left rfl]
  exact zero_lt_one

private lemma extinctionProbability_mem {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 ≤ smax) (r : Replication) (i : Fin (n + 1)) :
    0 ≤ extinctionProbability n r smin smax i ∧ extinctionProbability n r smin smax i ≤ 1 := by
  have : ∀ j, IsProbabilityMeasure (offspring n r smin smax j) :=
    (isBinarySplitting hn hmin hmax r).isProbabilityMeasure
  have h := extinctionProb_mem_Icc (offspring n r smin smax)
  exact ⟨h.1 i, h.2 i⟩

private lemma val_one {n : ℕ} (hn : 1 ≤ n) : ((1 : Fin (n + 1)) : ℕ) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp

-- Establishment is possible iff `n ≥ 2` and `2 ρ_het χ > 1`.
theorem establishmentProb_pos_iff {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmin0 : smin < 0) (hmax : -1 < smax) (r : Replication) :
    0 < establishmentProb n r smin smax ↔
      2 ≤ n ∧ 1 < 2 * divisionProb smax * segregationEigenvalue n r := by
  have h1 := val_one hn
  constructor
  · intro hpos
    by_contra hcon
    have hall : ∀ i, extinctionProbability n r smin smax i = 1 := by
      intro i
      by_cases h2 : 2 ≤ n
      · exact extinctionProbability_eq_one hn hmin hmin0 hmax r
          (not_lt.1 fun h => hcon ⟨h2, h⟩) i
      · have hn1 : n = 1 := by omega
        subst hn1
        exact extinctionProbability_hom le_rfl hmin hmin0 hmax.le r (by omega)
    cases r
    · simp only [establishmentProb, hall, sub_self, lt_irrefl] at hpos
    · simp only [establishmentProb, hall, mul_one] at hpos
      rw [sum_segregationPair, sum_mutantReplication hn, sub_self] at hpos
      exact lt_irrefl _ hpos
  · rintro ⟨h2, hsup⟩
    have hQ1 := extinctionProbability_lt_one hn hmin hmax r hsup (i := 1) (by omega)
      (by omega)
    cases r
    · simp only [establishmentProb]
      linarith
    · simp only [establishmentProb]
      have hQ := extinctionProbability_mem hn hmin hmax.le .random
      have hQ0 : extinctionProbability n .random smin smax 0 = 1 :=
        extinctionProbability_hom hn hmin hmin0 hmax.le .random (by simp)
      have hS : ∀ j k, 0 ≤ segregationPair n (mutantReplication n) j k := fun j k =>
        mul_nonneg (mutantReplication_nonneg _ _) (hypergeometricReal_nonneg _ _ _ _)
      have hsum := sum_segregationPair n (mutantReplication n)
      rw [sum_mutantReplication hn] at hsum
      -- `P_est = ∑ P(j, k) (1 - Q_j Q_k) ≥ P(1, 0) (1 - Q_1)`
      have e : 1 - ∑ j, ∑ k, segregationPair n (mutantReplication n) j k *
          (extinctionProbability n .random smin smax j *
            extinctionProbability n .random smin smax k) =
          ∑ j, ∑ k, segregationPair n (mutantReplication n) j k *
            (1 - extinctionProbability n .random smin smax j *
              extinctionProbability n .random smin smax k) := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
      rw [e]
      have hterm : ∀ j k, 0 ≤ segregationPair n (mutantReplication n) j k *
          (1 - extinctionProbability n .random smin smax j *
            extinctionProbability n .random smin smax k) := fun j k => by
        refine mul_nonneg (hS j k) (sub_nonneg.2 ?_)
        nlinarith [(hQ j).1, (hQ j).2, (hQ k).1, (hQ k).2]
      have hS10 : 0 < segregationPair n (mutantReplication n) 1 0 := by
        simp only [segregationPair, h1, Fin.val_zero, add_zero]
        refine mul_pos (mutantReplication_one_pos hn) ?_
        rw [hypergeometricReal_of_le (by omega)]
        have : 0 < (2 * n - 1).choose (n - 1) := Nat.choose_pos (by omega)
        have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
        simp only [Nat.choose_self, Nat.cast_one, one_mul]
        positivity
      calc (0 : ℝ) < segregationPair n (mutantReplication n) 1 0 *
            (1 - extinctionProbability n .random smin smax 1 *
              extinctionProbability n .random smin smax 0) := by
            rw [hQ0, mul_one]; exact mul_pos hS10 (by linarith)
        _ ≤ ∑ k, segregationPair n (mutantReplication n) 1 k *
            (1 - extinctionProbability n .random smin smax 1 *
              extinctionProbability n .random smin smax k) :=
            Finset.single_le_sum (fun k _ => hterm 1 k) (Finset.mem_univ 0)
        _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k, segregationPair n (mutantReplication n)
              j k * (1 - extinctionProbability n .random smin smax j *
                extinctionProbability n .random smin smax k))
            (fun j _ => Finset.sum_nonneg fun k _ => hterm j k) (Finset.mem_univ 1)

-- Eq. (6): the rescue probability in closed form.
theorem rescueProb_eq {u : ℝ} {n : ℕ} {N0 smin Pest : ℝ} (hmin0 : smin < 0) :
    rescueProb u n N0 smin Pest =
      1 - Real.exp (-(u * n * N0 * ((1 + smin) / |smin|) * Pest)) := by
  rw [rescueProb, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi hmin0 0, mul_zero, Real.exp_zero, abs_of_neg hmin0]
  congr 3
  field_simp

/-! ### The replication law of a new mutant -/

private lemma sum_range_choose' (n k : ℕ) : ∑ a ∈ range n, (a.choose k : ℝ) = n.choose (k + 1) := by
  rcases n with _ | n
  · simp
  · have h := Nat.sum_range_choose_mul_choose_sub n k 0
    simp only [Nat.choose_zero_right, mul_one, add_zero] at h
    exact_mod_cast h

private lemma sum_range_mul_choose (n k : ℕ) :
    ∑ a ∈ range n, (a : ℝ) * a.choose k = (k + 1) * n.choose (k + 2) + k * n.choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k]
    -- `(n - k) C(n, k) = (k + 1) C(n, k + 1)`
    have h := Nat.choose_succ_right_eq n k
    rcases Nat.lt_or_ge n k with hnk | hkn
    · rw [Nat.choose_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · have h' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
        rw [h]
      push_cast [Nat.cast_sub hkn] at h' ⊢
      linarith

-- `(m + 1) ∑_{ℓ < n} (n + ℓ) C(n - ℓ - 1, m - 1) = C(n, m) (2n + (n - 1) m)` for `1 ≤ m ≤ n`.
private lemma sum_mul_choose_mutant {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) + 1) * ∑ l ∈ range n, ((n + l : ℕ) : ℝ) * ((n - l - 1).choose (m - 1) : ℝ) =
      (n.choose m : ℝ) * (2 * n + ((n : ℝ) - 1) * m) := by
  rw [← Finset.sum_range_reflect]
  have e : ∀ a ∈ range n, ((n + (n - 1 - a) : ℕ) : ℝ) * ((n - (n - 1 - a) - 1).choose (m - 1) : ℝ) =
      (2 * (n : ℝ) - 1) * (a.choose (m - 1) : ℝ) - (a : ℝ) * (a.choose (m - 1) : ℝ) := by
    intro a ha
    have ha' := mem_range.1 ha
    rw [show n - (n - 1 - a) - 1 = a by omega, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_choose',
    sum_range_mul_choose]
  rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]
  have h := Nat.choose_succ_right_eq n m
  have h' : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by rw [h]
  push_cast [Nat.cast_sub hmn, Nat.cast_sub hm1] at h' ⊢
  nlinarith [h']

-- One mutant copy arising at the `(ℓ + 1)`-th replication:
-- `U_ℓ(m) C(2n - 1, m) m = (n + ℓ) C(n - ℓ - 1, m - 1)`.
private lemma polya_mutant_mul {n l m : ℕ} (hl : l < n) (hm1 : 1 ≤ m) :
    polyaUrnReal 1 (n + l) (n - l - 1) m * ((2 * n - 1).choose m : ℝ) * m =
      ((n + l : ℕ) : ℝ) * ((n - l - 1).choose (m - 1) : ℝ) := by
  rcases Nat.lt_or_ge (n - l) m with hlt | hle
  · rw [polyaUrnReal_eq_zero_of_lt (by omega),
      Nat.choose_eq_zero_of_lt (n := n - l - 1) (k := m - 1) (by omega)]
    simp
  · have h1 := polyaUrnReal_one_left_mul_choose (w := n + l) (by omega) (n - l - 1) (m - 1)
      (by omega)
    rw [show m - 1 + 1 = m by omega, show n + l + (n - l - 1) = 2 * n - 1 by omega,
      show 2 * n - 1 - (m - 1) - 1 = 2 * n - 1 - m by omega,
      show n - l - 1 - (m - 1) = n - l - m by omega] at h1
    -- trinomial revision and `C(2n-1, n-l) (n-l) = C(2n-1, n-l-1) (n+l)`
    have h2 := Nat.choose_mul (n := 2 * n - 1) (k := n - l) (s := m) hle
    have h2' : ((2 * n - 1).choose (n - l) : ℝ) * ((n - l).choose m : ℝ) =
        ((2 * n - 1).choose m : ℝ) * ((2 * n - 1 - m).choose (n - l - m) : ℝ) := by
      exact_mod_cast h2
    have h3 := Nat.choose_succ_right_eq (2 * n - 1) (n - l - 1)
    rw [show n - l - 1 + 1 = n - l by omega, show 2 * n - 1 - (n - l - 1) = n + l by omega] at h3
    have h3' : ((2 * n - 1).choose (n - l) : ℝ) * ((n - l : ℕ) : ℝ) =
        ((2 * n - 1).choose (n - l - 1) : ℝ) * ((n + l : ℕ) : ℝ) := by exact_mod_cast h3
    have h4 := Nat.add_one_mul_choose_eq (n - l - 1) (m - 1)
    rw [show n - l - 1 + 1 = n - l by omega, show m - 1 + 1 = m by omega] at h4
    have h4' : ((n - l : ℕ) : ℝ) * ((n - l - 1).choose (m - 1) : ℝ) =
        ((n - l).choose m : ℝ) * (m : ℝ) := by exact_mod_cast h4
    have hpos : (0 : ℝ) < ((2 * n - 1).choose (n - l - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hnl : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - l)
    -- multiply the goal by `C(2n - 1, n - l - 1) (n - l)`
    apply mul_left_cancel₀ (mul_pos hpos hnl).ne'
    have hP := h1
    calc ((2 * n - 1).choose (n - l - 1) : ℝ) * ((n - l : ℕ) : ℝ) *
          (polyaUrnReal 1 (n + l) (n - l - 1) m * ((2 * n - 1).choose m : ℝ) * m)
        = (polyaUrnReal 1 (n + l) (n - l - 1) m * ((2 * n - 1).choose (n - l - 1) : ℝ)) *
            ((2 * n - 1).choose m : ℝ) * ((n - l : ℕ) : ℝ) * m := by ring
      _ = ((2 * n - 1 - m).choose (n - l - m) : ℝ) * ((2 * n - 1).choose m : ℝ) *
            ((n - l : ℕ) : ℝ) * m := by rw [hP]
      _ = ((2 * n - 1).choose (n - l) : ℝ) * ((n - l).choose m : ℝ) * ((n - l : ℕ) : ℝ) * m := by
          rw [h2']; ring
      _ = ((2 * n - 1).choose (n - l) : ℝ) * ((n - l : ℕ) : ℝ) * (((n - l).choose m : ℝ) * m) := by
          ring
      _ = ((2 * n - 1).choose (n - l - 1) : ℝ) * ((n + l : ℕ) : ℝ) *
            (((n - l : ℕ) : ℝ) * ((n - l - 1).choose (m - 1) : ℝ)) := by rw [h3', h4']
      _ = _ := by ring

-- Dewan and Uecker's Eq. (5): the closed form of the replication law of a new mutant.
theorem mutantReplication_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    mutantReplication n m = (2 * n + ((n : ℝ) - 1) * m) / (n * m * (m + 1)) *
      ((n.choose m : ℝ) / (2 * n - 1).choose m) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hC : (0 : ℝ) < ((2 * n - 1).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hsum : (∑ l ∈ range n, polyaUrnReal 1 (n + l) (n - l - 1) m) * ((2 * n - 1).choose m : ℝ) *
      m * (m + 1) = (n.choose m : ℝ) * (2 * n + ((n : ℝ) - 1) * m) := by
    rw [← sum_mul_choose_mutant hm1 hmn]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [polya_mutant_mul (mem_range.1 hl) hm1]
    ring
  rw [mutantReplication]
  field_simp
  linarith [hsum]

/-! ### Heterozygote composition under random replication -/

/-- The heterozygous types `0 < i < n`. -/
def heterozygotes (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => 0 < (i : ℕ) ∧ (i : ℕ) < n

private lemma sum_heterozygotes (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ heterozygotes n, g i = ∑ b ∈ Ioo 0 n, g b := by
  rw [heterozygotes, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun b => if 0 < b ∧ b < n then g b else 0) (n + 1),
    ← Finset.sum_filter]
  congr 1
  ext b
  simp only [mem_filter, mem_range, mem_Ioo]
  omega

-- The daughters of a dividing cell are exchangeable.
theorem segregationPair_comm (n : ℕ) (R : ℕ → ℝ) (j k : Fin (n + 1)) :
    segregationPair n R j k = segregationPair n R k j := by
  have hj := Nat.lt_succ_iff.1 j.2
  have hk := Nat.lt_succ_iff.1 k.2
  simp only [segregationPair, add_comm (k : ℕ) j]
  congr 1
  rw [hypergeometricReal_of_le hj, hypergeometricReal_of_le hk, Nat.choose_symm_add]
  congr 3
  rw [show 2 * n - ((j : ℕ) + k) = (n - j) + (n - k) by omega, Nat.choose_symm_add]

-- The type law of the first daughter: `∑ₖ P(j, k) = ∑_m R m h(m, j)`.
theorem sum_segregationPair_left (n : ℕ) (R : ℕ → ℝ) (j : Fin (n + 1)) :
    ∑ k, segregationPair n R j k =
      ∑ m ∈ range (2 * n + 1), R m * hypergeometricReal (2 * n) m n j := by
  have h := sum_segregationPair_mul n R (fun a _ => if a = (j : ℕ) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (fun h' => ha (Fin.ext h'))]) (by simp)] at h
  simp only [ite_true] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq' (range (n + 1)) (j : ℕ), ite_eq_left (mem_range.2 j.2)]

-- **The uniform heterozygote composition is stable** (Dewan and Uecker 2025, proof of
-- Theorem 2, from their Lemma 1, Eq. (A2)). Under random replication, for `n ≥ 1` and every
-- heterozygous type `0 < j < n`, the probabilities that a dividing heterozygous cell has a first
-- daughter of type `j`, summed over the heterozygous parents, are the same:
-- `∑_{0 < i < n} P(i → j) = (n - 1)(2n + 1) / ((n + 1)(2n - 1))`.
theorem sum_heterozygotes_pairLaw_random {n : ℕ} (hn : 1 ≤ n) {j : Fin (n + 1)}
    (h0 : 0 < (j : ℕ)) (h1 : (j : ℕ) < n) :
    ∑ i ∈ heterozygotes n, ∑ k, pairLaw n .random i j k = segregationEigenvalue n .random := by
  simp only [pairLaw, sum_segregationPair_left]
  rw [sum_heterozygotes n (fun i => ∑ m ∈ range (2 * n + 1),
    replicationLaw n .random i m * hypergeometricReal (2 * n) m n j), Finset.sum_comm]
  simp only [← Finset.sum_mul, replicationLaw]
  have hW : ∀ m ∈ range (2 * n + 1), (∑ b ∈ Ioo 0 n, polyaUrnReal b (n - b) n m) *
      hypergeometricReal (2 * n) m n j =
      ((n : ℝ) - 1) / (2 * n - 1) * hypergeometricReal (2 * n) m n j := by
    intro m hm
    rw [sum_Ioo_polyaUrnReal hn]
    have hcast : (((n + n : ℕ) : ℝ) - 1) = 2 * n - 1 := by push_cast; ring
    rw [hcast]
    split_ifs with hm'
    · rfl
    · -- `m = 0` or `m = 2n`: the hypergeometric weight vanishes for a heterozygous `j`
      simp only [mem_range] at hm
      rw [hypergeometricReal_of_le h1.le]
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · rw [hm0, Nat.choose_eq_zero_of_lt h0]; simp
      · have hm2 : m = 2 * n := by omega
        rw [hm2, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < n - j)]
        simp
  rw [Finset.sum_congr rfl hW, ← Finset.mul_sum, sum_hypergeometricReal_marked h1.le
    (by omega : n ≤ 2 * n), segregationEigenvalue]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have : (n : ℝ) + 1 ≠ 0 := by linarith
  push_cast
  field_simp

/-! ### Long-run composition of the heterozygotes under random replication -/

-- The mean offspring matrix of the plasmid model: `M i l = 2 ρ_i P(i → l)`, with
-- `P(i → l) = ∑ₖ P_i(l, k)` the probability that a given daughter has type `l`.
private noncomputable def meanOffspring (n : ℕ) (r : Replication) (smin smax : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i l => 2 * splitProb n smin smax i * ∑ k, pairLaw n r i l k

private lemma meanOffspring_nonneg {n : ℕ} {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 ≤ smax) (r : Replication) (i l : Fin (n + 1)) :
    0 ≤ meanOffspring n r smin smax i l := by
  have hρ : 0 ≤ splitProb n smin smax i := by
    simp only [splitProb, dominantFitness]
    split_ifs
    · exact divisionProb_nonneg hmin
    · exact divisionProb_nonneg hmax
  exact mul_nonneg (mul_nonneg zero_le_two hρ)
    (Finset.sum_nonneg fun k _ => pairLaw_nonneg n r i l k)

private lemma meanMatrix_offspring {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 ≤ smax) (r : Replication) (i l : Fin (n + 1)) :
    meanMatrix (offspring n r smin smax) i l =
      ENNReal.ofReal (meanOffspring n r smin smax i l) := by
  rw [offspring, meanMatrix_binaryOffspring (isBinarySplitting hn hmin hmax r), meanOffspring]
  congr 1
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [pairLaw]
  simp_rw [segregationPair_comm n _ _ l]
  ring

-- Mean numbers of cells: `E_i[Z_k(j)] = (M ^ k) i j`.
private lemma toReal_lintegral_law {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 ≤ smax) (r : Replication) (i j : Fin (n + 1)) (k : ℕ) :
    (∫⁻ x, (x j : ℝ≥0∞) ∂(law (offspring n r smin smax) i k)).toReal =
      (meanOffspring n r smin smax ^ k) i j := by
  have : ∀ l, IsProbabilityMeasure (offspring n r smin smax l) :=
    (isBinarySplitting hn hmin hmax r).isProbabilityMeasure
  have hpow : ∀ k : ℕ, (∀ a b, 0 ≤ (meanOffspring n r smin smax ^ k) a b) ∧
      ∀ a b, (meanMatrix (offspring n r smin smax) ^ k) a b =
        ENNReal.ofReal ((meanOffspring n r smin smax ^ k) a b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ =>
          mul_nonneg (ih.1 a l) (meanOffspring_nonneg hmin hmax r l b)
      · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
          ENNReal.ofReal_sum_of_nonneg fun l _ =>
            mul_nonneg (ih.1 a l) (meanOffspring_nonneg hmin hmax r l b)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ih.2, meanMatrix_offspring hn hmin hmax r,
          ENNReal.ofReal_mul (ih.1 a l)]
  rw [lintegral_law, (hpow k).2, ENNReal.toReal_ofReal ((hpow k).1 i j)]

-- Under random replication a heterozygous cell can have a daughter of every type.
private lemma pairLaw_random_pos {n : ℕ} {a : Fin (n + 1)} (h0 : 0 < (a : ℕ)) (h1 : (a : ℕ) < n)
    (b : Fin (n + 1)) : 0 < pairLaw n .random a b a := by
  have hb := Nat.lt_succ_iff.1 b.2
  refine mul_pos (polyaUrnReal_pos (by omega) (by omega) n _ (by omega) (by omega)) ?_
  rw [hypergeometricReal_of_le hb]
  have : 0 < ((b : ℕ) + a).choose b := Nat.choose_pos (by omega)
  have : 0 < (2 * n - ((b : ℕ) + a)).choose (n - b) := Nat.choose_pos (by omega)
  have : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  positivity

-- **Long-run composition of the heterozygotes** (Dewan and Uecker 2025, Theorem 2, second
-- sentence). Under random replication, for `n ≥ 2`, `s_min ≥ -1` and `s_max > -1`, let
-- `E_i[Z_k(j)]` be the mean number of cells of type `j` in generation `k` of the lineage of one
-- type-`i` cell. For heterozygous types `i` and `j`, the share of type `j` among the heterozygotes,
-- `E_i[Z_k(j)] / ∑_{0 < l < n} E_i[Z_k(l)]`, tends to `1 / (n - 1)` as `k → ∞`: in the long run all
-- heterozygous types are equally abundant.
theorem tendsto_heterozygote_share {n : ℕ} (hn : 2 ≤ n) {smin smax : ℝ} (hmin : -1 ≤ smin)
    (hmax : -1 < smax) {i j : Fin (n + 1)} (hi : i ∈ heterozygotes n)
    (hj : j ∈ heterozygotes n) :
    Tendsto (fun k => (∫⁻ x, (x j : ℝ≥0∞) ∂(law (offspring n .random smin smax) i k)).toReal /
        ∑ l ∈ heterozygotes n,
          (∫⁻ x, (x l : ℝ≥0∞) ∂(law (offspring n .random smin smax) i k)).toReal)
      atTop (𝓝 (1 / ((n : ℝ) - 1))) := by
  have hn1 : 1 ≤ n := by omega
  simp_rw [toReal_lintegral_law hn1 hmin hmax.le .random]
  set A := meanOffspring n .random smin smax with hA
  set S := heterozygotes n with hS
  have memS : ∀ a : Fin (n + 1), a ∈ S ↔ 0 < (a : ℕ) ∧ (a : ℕ) < n := fun a => by
    simp [hS, heterozygotes]
  set v : Fin (n + 1) → ℝ := fun a => (a : ℝ) * ((n : ℝ) - a) with hv
  have hvpos : ∀ a ∈ S, 0 < v a := fun a ha => by
    obtain ⟨h0, h1⟩ := (memS a).1 ha
    have h1' : (a : ℝ) < n := by exact_mod_cast h1
    have h0' : (0 : ℝ) < a := by exact_mod_cast h0
    exact mul_pos h0' (by linarith)
  have hvzero : ∀ a, a ∉ S → v a = 0 := fun a ha => by
    have hle := Nat.lt_succ_iff.1 a.2
    rw [memS] at ha
    rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
    · simp only [hv, h, Nat.cast_zero, zero_mul]
    · have : (a : ℕ) = n := by omega
      simp only [hv, this, sub_self, mul_zero]
  have hρ : 0 < divisionProb smax := div_pos (by linarith) (by linarith)
  have hχ : 0 < segregationEigenvalue n .random := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [segregationEigenvalue]
    exact div_pos (by nlinarith) (by nlinarith)
  set ρ := 2 * divisionProb smax * segregationEigenvalue n .random with hρdef
  have hρpos : 0 < ρ := by positivity
  -- the rows of `A` on heterozygous parents
  have hArow : ∀ a ∈ S, ∀ b, A a b = 2 * divisionProb smax * ∑ k, pairLaw n .random a b k := by
    intro a ha b
    obtain ⟨h0, h1⟩ := (memS a).1 ha
    simp only [hA, meanOffspring, splitProb_het h0 h1]
  -- homozygous parents have no heterozygous children
  have hAhom : ∀ a, a ∉ S → ∀ b ∈ S, A a b = 0 := by
    intro a ha b hb
    have hah : (a : ℕ) = 0 ∨ (a : ℕ) = n := by
      rw [memS] at ha
      have := Nat.lt_succ_iff.1 a.2
      omega
    simp only [hA, meanOffspring]
    rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
    rw [pairLaw_hom hn1 .random hah, ite_eq_right]
    rintro ⟨rfl, -⟩
    exact ha hb
  -- the Doob transform `P b c = A b c v c / (ρ v b)` on the heterozygotes
  let P : Matrix S S ℝ := fun b c => A b c * v c / (ρ * v b)
  have hconj : ∀ k : ℕ, ∀ b c : S, (A ^ k) b c = ρ ^ k * v b * (P ^ k) b c / v c := by
    intro k
    induction k with
    | zero =>
      intro b c
      rw [pow_zero, pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases hbc : b = c
      · subst hbc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        field_simp [(hvpos b b.2).ne']
      · rw [ite_eq_right (fun h => hbc (Subtype.ext h)), ite_eq_right hbc]
        simp
    | succ k ih =>
      intro b c
      have eA : (A ^ (k + 1)) b c = ∑ l, (A ^ k) b l * A l c := by
        rw [pow_succ, Matrix.mul_apply]
      have eP : (P ^ (k + 1)) b c = ∑ l, (P ^ k) b l * P l c := by
        rw [pow_succ, Matrix.mul_apply]
      rw [eA, eP]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun l _ hl => by
        rw [hAhom l hl c c.2, mul_zero]]
      rw [← Finset.sum_coe_sort S, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih b l]
      have hl := (hvpos l l.2).ne'
      have hc := (hvpos c c.2).ne'
      simp only [P]
      field_simp
      ring
  have hstoch : P ∈ Matrix.rowStochastic ℝ S := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun b c => ?_, fun b => ?_⟩
    · exact div_nonneg (mul_nonneg (meanOffspring_nonneg (n := n) hmin hmax.le .random
        (b : Fin (n + 1)) c) (hvpos c c.2).le) (mul_pos hρpos (hvpos b b.2)).le
    · simp only [P]
      rw [← Finset.sum_div, div_eq_one_iff_eq (mul_pos hρpos (hvpos b b.2)).ne',
        Finset.sum_coe_sort S (fun c => A b c * v c),
        Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by rw [hvzero c hc, mul_zero]]
      have h := sum_pairLaw_mul_fst hn1 .random b
      calc ∑ c, A b c * v c
          = ∑ c, 2 * divisionProb smax * ∑ k, pairLaw n .random b c k * v c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hArow b b.2, mul_assoc, Finset.sum_mul]
        _ = 2 * divisionProb smax * ∑ c, ∑ k, pairLaw n .random b c k * v c := by
            rw [Finset.mul_sum]
        _ = 2 * divisionProb smax * (segregationEigenvalue n .random * v b) := by
            simp only [hv]
            rw [h]
        _ = ρ * v b := by rw [hρdef]; ring
  set V := ∑ c ∈ S, v c with hVdef
  have hV : 0 < V := by
    have hne : S.Nonempty := ⟨j, hj⟩
    exact Finset.sum_pos (fun c hc => hvpos c hc) hne
  let π : S → ℝ := fun c => v c / V
  have hπ0 : ∀ c, 0 ≤ π c := fun c => div_nonneg (hvpos c c.2).le hV.le
  have hπ1 : ∑ c, π c = 1 := by
    simp only [π]
    rw [← Finset.sum_div, Finset.sum_coe_sort S v, div_self hV.ne']
  have hstat : Matrix.vecMul π P = π := by
    funext c
    simp only [Matrix.vecMul, dotProduct, π, P]
    have e : ∀ b : S, v b / V * (A b c * v c / (ρ * v b)) = v c / (ρ * V) * A b c := fun b => by
      have := (hvpos b b.2).ne'
      field_simp
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_coe_sort S (fun b => A b c)]
    have hsum : ∑ b ∈ S, A b c = ρ := by
      rw [Finset.sum_congr rfl fun b hb => hArow b hb c, ← Finset.mul_sum]
      obtain ⟨h0, h1⟩ := (memS c).1 c.2
      rw [sum_heterozygotes_pairLaw_random hn1 h0 h1]
    rw [hsum]
    field_simp
  have hprim : P.IsPrimitive := by
    refine ⟨hstoch.1, 1, one_pos, fun b c => ?_⟩
    rw [pow_one]
    obtain ⟨h0, h1⟩ := (memS b).1 b.2
    refine div_pos (mul_pos ?_ (hvpos c c.2)) (mul_pos hρpos (hvpos b b.2))
    rw [hArow b b.2]
    exact mul_pos (by positivity) (lt_of_lt_of_le (pairLaw_random_pos h0 h1 c)
      (Finset.single_le_sum (fun k _ => pairLaw_nonneg n .random b c k)
        (Finset.mem_univ (b : Fin (n + 1)))))
  -- the shares in terms of `P`
  have hshare : ∀ k : ℕ, (A ^ k) i j / ∑ l ∈ S, (A ^ k) i l =
      ((P ^ k) ⟨i, hi⟩ ⟨j, hj⟩ / v j) / ∑ l : S, (P ^ k) ⟨i, hi⟩ l / v l := by
    intro k
    have hvi := (hvpos i hi).ne'
    have hρk : ρ ^ k ≠ 0 := pow_ne_zero _ hρpos.ne'
    have e1 : (A ^ k) i j = (ρ ^ k * v i) * ((P ^ k) ⟨i, hi⟩ ⟨j, hj⟩ / v j) := by
      have := hconj k ⟨i, hi⟩ ⟨j, hj⟩
      simp only at this
      rw [this]
      ring
    have e2 : ∑ l ∈ S, (A ^ k) i l = (ρ ^ k * v i) * ∑ l : S, (P ^ k) ⟨i, hi⟩ l / v l := by
      rw [← Finset.sum_coe_sort S (fun l => (A ^ k) i l), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := hconj k ⟨i, hi⟩ l
      simp only at this
      rw [this]
      ring
    rw [e1, e2, mul_div_mul_left _ _ (mul_ne_zero hρk hvi)]
  simp_rw [hshare]
  have hlim : ∀ l : S, Tendsto (fun k => (P ^ k) ⟨i, hi⟩ l / v l) atTop (𝓝 (π l / v l)) :=
    fun l => (MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply hstoch hprim
      hπ0 hπ1 hstat ⟨i, hi⟩ l).div_const _
  have hcard : (S.card : ℝ) = (n : ℝ) - 1 := by
    have h := sum_heterozygotes n (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo] at h
    rw [h, Nat.cast_sub (by omega)]
    simp
  have hπv : ∀ l : S, π l / v l = 1 / V := fun l => by
    have := (hvpos l l.2).ne'
    simp only [π]
    field_simp
  have hlimit : (π ⟨j, hj⟩ / v j) / ∑ l : S, π l / v l = 1 / ((n : ℝ) - 1) := by
    simp_rw [hπv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard]
    have : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp
  rw [← hlimit]
  refine (hlim ⟨j, hj⟩).div (tendsto_finsetSum _ fun l _ => hlim l) ?_
  simp_rw [hπv]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (by
    rw [Finset.card_univ, Fintype.card_coe]
    exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne') (by positivity)

/-! ### The main theorem -/

/-- **Copy-number threshold for rescue by plasmid heterozygosity** (Dewan and Uecker 2025,
Theorems 1 and 2 and Eq. (6)). Cells carry `n ≥ 1` plasmid copies; a cell with `i` mutant copies
divides at rate `1 + s_i` and dies at rate `1`, under the dominant fitness function with
`-1 < s_min < 0 < s_max` (`s_i = s_min` for `i ∈ {0, n}` and `s_max` otherwise), and its plasmids
are replicated by scheme `r` (regular or random) and split uniformly into two daughters of `n`
copies each. Lineages are followed in discrete generations: a type-`i` cell divides before dying
with probability `ρ_i = (1 + s_i) / (2 + s_i)` (`divisionProb`), and `Q_i` is the extinction
probability of the lineage of one type-`i` cell (`extinctionProbability`). Let `s*` be
`threshold n r`: `2 / (2n - 3)` for regular and `4n / (2n² - 3n - 1)` for random replication.
Then:

1. for every heterozygous type `0 < i < n`, the lineage of one type-`i` cell has positive
   probability of establishment, `1 - Q_i > 0`, iff `s_max > s*`;
2. the establishment probability `P_est` of a new mutation (`establishmentProb`: `1 - Q_1` under
   regular replication, Eq. (5) under random replication) is positive iff `n ≥ 2` and
   `s_max > s*`;
3. for a homozygous wild-type population of initial size `N0 > 0` and a per-copy mutation rate
   `u > 0`, the rescue probability `rescueProb u n N0 s_min P_est` is
   `1 - exp (-u n N0 (1 + s_min) / |s_min| P_est)`, and it is positive iff `n ≥ 2` and
   `s_max > s*`;
4. the thresholds are `2` (regular) and `8` (random) at `n = 2`, decrease strictly in `n ≥ 2`,
   and tend to `0` as `n → ∞`;
5. under random replication and for `n ≥ 2`, in the long run all heterozygous types are equally
   abundant: for heterozygous types `i` and `j`, the share
   `E_i[Z_k(j)] / ∑_{0 < l < n} E_i[Z_k(l)]` of type `j` among the mean numbers of heterozygous
   cells in generation `k` of the lineage of one type-`i` cell tends to `1 / (n - 1)`. -/
theorem copyNumberThreshold_rescue {n : ℕ} (hn : 1 ≤ n) {smin smax : ℝ} (hmin : -1 < smin)
    (hmin0 : smin < 0) (hmax : 0 < smax) (r : Replication) :
    (∀ i : Fin (n + 1), 0 < (i : ℕ) → (i : ℕ) < n →
      (0 < 1 - extinctionProbability n r smin smax i ↔ threshold n r < smax)) ∧
    (0 < establishmentProb n r smin smax ↔ 2 ≤ n ∧ threshold n r < smax) ∧
    (∀ {u N0 : ℝ}, 0 < u → 0 < N0 →
      rescueProb u n N0 smin (establishmentProb n r smin smax) =
          1 - Real.exp (-(u * n * N0 * ((1 + smin) / |smin|) * establishmentProb n r smin smax)) ∧
        (0 < rescueProb u n N0 smin (establishmentProb n r smin smax) ↔
          2 ≤ n ∧ threshold n r < smax)) ∧
    threshold 2 .regular = 2 ∧ threshold 2 .random = 8 ∧
    (∀ m, 2 ≤ m → threshold (m + 1) r < threshold m r) ∧
    Tendsto (fun m : ℕ => threshold m r) atTop (𝓝 0) ∧
    (r = .random → 2 ≤ n → ∀ i ∈ heterozygotes n, ∀ j ∈ heterozygotes n,
      Tendsto (fun k => (∫⁻ x, (x j : ℝ≥0∞) ∂(law (offspring n r smin smax) i k)).toReal /
          ∑ l ∈ heterozygotes n, (∫⁻ x, (x l : ℝ≥0∞) ∂(law (offspring n r smin smax) i k)).toReal)
        atTop (𝓝 (1 / ((n : ℝ) - 1)))) := by
  have hmax' : -1 < smax := by linarith
  have hest := establishmentProb_pos_iff hn hmin.le hmin0 hmax' r
  have hest' : 0 < establishmentProb n r smin smax ↔ 2 ≤ n ∧ threshold n r < smax := by
    rw [hest]
    exact ⟨fun ⟨h2, h⟩ => ⟨h2, (one_lt_iff_threshold_lt h2 r hmax').1 h⟩,
      fun ⟨h2, h⟩ => ⟨h2, (one_lt_iff_threshold_lt h2 r hmax').2 h⟩⟩
  refine ⟨fun i h0 h1 => ?_, hest', fun {u N0} hu hN0 => ?_, threshold_two_regular,
    threshold_two_random, fun m hm => threshold_succ_lt hm r, tendsto_threshold r,
    fun hr h2 i hi j hj => ?_⟩
  · have h2 : 2 ≤ n := by omega
    rw [sub_pos, ← one_lt_iff_threshold_lt h2 r hmax']
    constructor
    · intro hlt
      by_contra hcon
      have := extinctionProbability_eq_one hn hmin.le hmin0 hmax' r (not_lt.1 hcon) i
      linarith
    · intro hsup
      exact extinctionProbability_lt_one hn hmin.le hmax' r hsup h0 h1
  · rw [rescueProb_eq hmin0]
    refine ⟨rfl, ?_⟩
    have hc : 0 < u * n * N0 * ((1 + smin) / |smin|) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have : 0 < |smin| := abs_pos.2 hmin0.ne
      have : 0 < 1 + smin := by linarith
      positivity
    have key : ∀ x : ℝ, 0 < 1 - Real.exp (-x) ↔ 0 < x := fun x => by
      rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
      constructor <;> intro h <;> linarith
    rw [key, ← hest']
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  · subst hr
    exact tendsto_heterozygote_share h2 hmin.le hmax' hi hj

end Domains.Biology.PopulationGenetics.PlasmidHeterozygosity
