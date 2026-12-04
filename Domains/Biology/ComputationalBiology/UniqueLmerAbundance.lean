/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.EmpiricalL1Deviation
public import Mathlib.Data.List.Infix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sample size for abundance estimation from unique `L`-mers

A reference collection `G : κ → List β` holds genomes over an alphabet `β`. A word is unique to
the genome `G k` when it is a contiguous substring of `G k` and of no other reference genome. A
sample contains the reference genomes `s i` (`s : ι → κ`, injective) with abundances `p i`. A
genome `g` is given the `n^L = numLmers L g = |g| + 1 - L` offsets `j < n^L` and the `L`-mers
`lmer L g j` at them; `q` is the proportion of offsets whose `L`-mer is unique. A read is a pair
`(i, j)`: the `L`-mer of `G (s i)` at the offset `j`. Each read has law `readLaw`, which puts the
weight `p i / ∑ i', p i' * n_i'` on each of the `n_i` offsets of `G (s i)`; on `s i` these
weights add up to `p'_i = p i * n_i / ∑ i', p i' * n_i'` (`unnormalizedAbundance`). Given `n`
reads, `c_i` (`assignedReads`) counts the reads whose `L`-mer is unique to `s i`, and the
abundance estimate is `p̂_i = c_i / (q_i * n)`.

Since the sample genomes are distinct, the `L`-mer of a read is unique to `s i` exactly when the
read comes from `s i` at an offset holding a unique `L`-mer, so the counts of the `a` sample genomes
and of the reads assigned to none of them form the empirical distribution of `n` draws over
`a + 1` cells, with cell probabilities `p'_i * q_i`. The `L¹` deviation inequality
`MathlibExt.Probability.EmpiricalL1Deviation.measureReal_le_empiricalL1Dist_le_of_le` then gives
the three sample-size bounds of Zhu et al.: dividing the `i`-th error by `q_i ≥ q_min` costs a
factor `1 / q_min`, and a deviation smaller than `p'_min * q_min` leaves every count positive.

## Main definitions

* `lmer`, `numLmers`: the `L`-mer of a genome at an offset and the number of offsets.
* `IsUniqueTo`, `uniqueLmerCount`, `uniqueFraction`: unique words, the number of offsets of a
  reference genome holding a unique `L`-mer, and their proportion `q`.
* `lmerMass`, `unnormalizedAbundance`, `readLaw`: the normalizing constant, the unnormalized
  abundance `p'` and the law of one read.
* `assignedReads`, `abundanceEstimate`: the counts `c_i` and the estimates `p̂_i`.
* `minUniqueFraction`, `minUnnormalizedAbundance`: `q_min` and `p'_min`.

## Main results

* `readLaw_real_isUniqueTo`: a read is unique to `s i` with probability `p'_i * q_i`.
* `measureReal_forall_assignedReads_pos`: part (i) of Theorem 1, every sample genome receives a
  read with probability at least `1 - ζ`.
* `measureReal_sum_abs_abundanceEstimate_sub_le`: part (ii), the `L¹` error is at most `ε`.
* `measureReal_sum_abs_abundanceEstimate_sub_le_sqrt`: part (iii), the error bound for given `n`.
* `sampleSizeBound`: the three parts together.

Source: K. Zhu, A. A. Schäffer, W. Robinson, J. Xu, E. Ruppin, A. F. Ergun, Y. Ye and
S. C. Sahinalp, *Strain level microbial detection and quantification with applications to single
cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open MathlibExt.Probability.EmpiricalL1Deviation

namespace Domains.Biology.ComputationalBiology.UniqueLmerAbundance

variable {β κ ι : Type*}

/-- **The L-mer of a genome at an offset.** For a genome `g : List β`, a length `L` and an
offset `j`, `lmer L g j = (g.drop j).take L`, the letters of `g` at the positions
`j, …, j + L - 1` (zero-based); it has fewer than `L` letters when `j + L > g.length`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1 (a read of length `L` sampled at a position of a
genome). -/
def lmer (L : ℕ) (g : List β) (j : ℕ) : List β :=
  (g.drop j).take L

/-- **Number of L-mers of a genome.** For a genome `g` and a length `L`,
`numLmers L g = g.length + 1 - L` with natural subtraction, written `n^L` in the source; it is
`0` when `L > g.length`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1 (`n_i^L`, the total number of `L`-mers on `s_i`). -/
def numLmers (L : ℕ) (g : List β) : ℕ :=
  g.length + 1 - L

/-- **Word unique to a reference genome.** For reference genomes `G : κ → List β`, a word `w` is
unique to `G k` when `w` is an infix (contiguous substring) of `G k` and of no `G k'` with
`k' ≠ k`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Introduction (substrings
present in one genome of the index dataset) and Methods, Theorem 1 (unique `L`-mers). -/
def IsUniqueTo (G : κ → List β) (w : List β) (k : κ) : Prop :=
  w <:+: G k ∧ ∀ k', k' ≠ k → ¬ w <:+: G k'

/-- **Deciding uniqueness of a word.** Over an alphabet with decidable equality and a finite
collection of reference genomes with decidable equality of indices, whether a word is unique to
`G k` is decidable: it is a conjunction of an infix test and a finite universal statement.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (unique
`L`-mers). -/
instance decidableIsUniqueTo [DecidableEq β] [Fintype κ] [DecidableEq κ] (G : κ → List β)
    (w : List β) (k : κ) : Decidable (IsUniqueTo G w k) :=
  inferInstanceAs (Decidable (w <:+: G k ∧ ∀ k', k' ≠ k → ¬ w <:+: G k'))

/-- **L-mers are substrings of their genome.** For every genome `g`, length `L` and offset `j`,
the `L`-mer `lmer L g j` is an infix of `g`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (reads are
error-free substrings of the genome they are sampled from). -/
theorem lmer_isInfix (L : ℕ) (g : List β) (j : ℕ) : lmer L g j <:+: g :=
  (List.take_prefix L (g.drop j)).isInfix.trans (List.drop_suffix j g).isInfix

section Counts

variable [DecidableEq β] [Fintype κ] [DecidableEq κ]

/-- **Number of offsets holding a unique L-mer.** For reference genomes `G` and an index `k`,
the number of offsets `j < numLmers L (G k)` such that `lmer L (G k) j` is unique to `G k`; equal
`L`-mers at different offsets are counted once per offset.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the unique
`L`-mers on `s_i`). -/
def uniqueLmerCount (L : ℕ) (G : κ → List β) (k : κ) : ℕ :=
  #{j ∈ range (numLmers L (G k)) | IsUniqueTo G (lmer L (G k) j) k}

/-- **Proportion of unique L-mers.** For reference genomes `G` and an index `k`,
`uniqueFraction L G k = uniqueLmerCount L G k / numLmers L (G k)`, written `q` in the source; it
is `0` when `numLmers L (G k) = 0`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (`q_i`, the
proportion of unique `L`-mers on `s_i`). -/
noncomputable def uniqueFraction (L : ℕ) (G : κ → List β) (k : κ) : ℝ :=
  uniqueLmerCount L G k / numLmers L (G k)

/-- **Reads assigned to a sample genome.** For reads `x : Fin n → ι × ℕ`, where the read `x t`
is `lmer L (G (s (x t).1)) (x t).2`, and a sample index `i`, this is the number of reads `t`
whose `L`-mer is unique to `G (s i)`, written `c_i` in the source.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (`c_i`, the
number of reads assigned to `s_i`). -/
def assignedReads {n : ℕ} (L : ℕ) (G : κ → List β) (s : ι → κ) (x : Fin n → ι × ℕ)
    (i : ι) : ℕ :=
  #{t | IsUniqueTo G (lmer L (G (s (x t).1)) (x t).2) (s i)}

/-- **Abundance estimate from unique L-mers.** For `n` reads `x` and a sample index `i`,
`p̂_i = c_i / (q_i * n)` with `c_i = assignedReads L G s x i` and
`q_i = uniqueFraction L G (s i)`; it is `0` when `q_i * n = 0`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1, parts (ii)
and (iii) (`p̂_i = c_i / q_i n`). -/
noncomputable def abundanceEstimate {n : ℕ} (L : ℕ) (G : κ → List β) (s : ι → κ)
    (x : Fin n → ι × ℕ) (i : ι) : ℝ :=
  assignedReads L G s x i / (uniqueFraction L G (s i) * n)

/-- **Smallest proportion of unique L-mers.** For a nonempty finite sample `s : ι → κ`,
`q_min = min_i uniqueFraction L G (s i)`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1
(`q_min = min_i q_i`). -/
noncomputable def minUniqueFraction [Fintype ι] [Nonempty ι] (L : ℕ) (G : κ → List β)
    (s : ι → κ) : ℝ :=
  univ.inf' univ_nonempty fun i => uniqueFraction L G (s i)

end Counts

/-- **Normalizing constant of the read law.** For a finite sample `s : ι → κ` with abundances
`p : ι → ℝ`, `lmerMass L G s p = ∑ i, p i * numLmers L (G (s i))`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the
denominator `∑_{i'} p_{i'} n_{i'}^L` of `p_i'`). -/
noncomputable def lmerMass [Fintype ι] (L : ℕ) (G : κ → List β) (s : ι → κ) (p : ι → ℝ) : ℝ :=
  ∑ i, p i * numLmers L (G (s i))

/-- **Unnormalized abundance.** For a finite sample `s : ι → κ` with abundances `p`,
`p'_i = p i * numLmers L (G (s i)) / lmerMass L G s p`; it is `0` when `lmerMass L G s p = 0`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the
“unnormalized” abundance `p_i'`). -/
noncomputable def unnormalizedAbundance [Fintype ι] (L : ℕ) (G : κ → List β) (s : ι → κ)
    (p : ι → ℝ) (i : ι) : ℝ :=
  p i * numLmers L (G (s i)) / lmerMass L G s p

/-- **Smallest unnormalized abundance.** For a nonempty finite sample `s : ι → κ` with abundances
`p`, `p'_min = min_i unnormalizedAbundance L G s p i`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the
unnormalized abundances `p_i'` of its statement and the identification threshold of part (i)). -/
noncomputable def minUnnormalizedAbundance [Fintype ι] [Nonempty ι] (L : ℕ) (G : κ → List β)
    (s : ι → κ) (p : ι → ℝ) : ℝ :=
  univ.inf' univ_nonempty (unnormalizedAbundance L G s p)

/-- **Law of one read.** For a finite sample `s : ι → κ` with abundances `p`, the measure on read
coordinates `(i, j) : ι × ℕ` (sample genome `s i`, offset `j`) given by
`∑ i, ∑ j ∈ range (numLmers L (G (s i))), ENNReal.ofReal (p i / lmerMass L G s p) • dirac (i, j)`,
the weight `ENNReal.ofReal (p i / lmerMass L G s p)` on each coordinate `(i, j)` with
`j < numLmers L (G (s i))`; `ENNReal.ofReal` sends a negative weight to `0`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (reads
sampled independently and uniformly at random from all positions on a genome `s_i` distributed
according to the abundances). -/
noncomputable def readLaw [Fintype ι] [MeasurableSpace ι] (L : ℕ) (G : κ → List β) (s : ι → κ)
    (p : ι → ℝ) : Measure (ι × ℕ) :=
  ∑ i, ∑ j ∈ range (numLmers L (G (s i))),
    ENNReal.ofReal (p i / lmerMass L G s p) • Measure.dirac (i, j)

section Law

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {L : ℕ} {G : κ → List β}
  {s : ι → κ} {p : ι → ℝ}

private theorem readLaw_apply_eq_ofReal (hp : ∀ i, 0 ≤ p i) (S : Set (ι × ℕ))
    [DecidablePred (· ∈ S)] :
    readLaw L G s p S = ENNReal.ofReal (∑ i, ∑ j ∈ range (numLmers L (G (s i))),
      if (i, j) ∈ S then p i / lmerMass L G s p else 0) := by
  have hZ : 0 ≤ lmerMass L G s p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)
  have hw : ∀ i, 0 ≤ p i / lmerMass L G s p := fun i => div_nonneg (hp i) hZ
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [hw i, le_rfl]]
  simp only [readLaw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by
    split_ifs
    exacts [hw i, le_rfl]]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Probability of a set of reads.** For nonnegative abundances `p` and a set `S` of read
coordinates, the probability of `S` under `readLaw L G s p` is the sum of
`p i / lmerMass L G s p` over the coordinates `(i, j) ∈ S` with `j < numLmers L (G (s i))`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the
sampling of reads). -/
theorem readLaw_real_apply (hp : ∀ i, 0 ≤ p i) (S : Set (ι × ℕ)) [DecidablePred (· ∈ S)] :
    (readLaw L G s p).real S = ∑ i, ∑ j ∈ range (numLmers L (G (s i))),
      if (i, j) ∈ S then p i / lmerMass L G s p else 0 := by
  have hZ : 0 ≤ lmerMass L G s p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Nat.cast_nonneg _)
  rw [measureReal_def, readLaw_apply_eq_ofReal hp, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    exacts [div_nonneg (hp i) hZ, le_rfl]

/-- **The read law is a probability measure.** For nonnegative abundances `p` with
`lmerMass L G s p > 0`, `readLaw L G s p` is a probability measure.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (the
sampling of reads). -/
theorem isProbabilityMeasure_readLaw (hp : ∀ i, 0 ≤ p i) (hZ : 0 < lmerMass L G s p) :
    IsProbabilityMeasure (readLaw L G s p) := by
  classical
  constructor
  rw [readLaw_apply_eq_ofReal hp]
  simp only [Set.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : ∑ i, (numLmers L (G (s i)) : ℝ) * (p i / lmerMass L G s p) = 1 := by
    have e : ∀ i, (numLmers L (G (s i)) : ℝ) * (p i / lmerMass L G s p) =
        p i * numLmers L (G (s i)) / lmerMass L G s p := fun i => by ring
    simp_rw [e]
    rw [← Finset.sum_div]
    change lmerMass L G s p / lmerMass L G s p = 1
    exact div_self hZ.ne'
  rw [hsum, ENNReal.ofReal_one]

/-- **Probability that a read is assigned to a sample genome.** For an injective sample
`s : ι → κ` with nonnegative abundances `p` and a sample index `i`, a read drawn from
`readLaw L G s p` has an `L`-mer unique to `G (s i)` with probability
`unnormalizedAbundance L G s p i * uniqueFraction L G (s i)`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (a read is
assigned to `s_i` when it contains a unique `L`-mer of `s_i`). -/
theorem readLaw_real_isUniqueTo [DecidableEq β] [Fintype κ] [DecidableEq κ]
    (hs : Function.Injective s) (hp : ∀ i, 0 ≤ p i) (i : ι) :
    (readLaw L G s p).real {r | IsUniqueTo G (lmer L (G (s r.1)) r.2) (s i)} =
      unnormalizedAbundance L G s p i * uniqueFraction L G (s i) := by
  have hoff : ∀ i' ∈ (univ : Finset ι), i' ≠ i →
      (∑ j ∈ range (numLmers L (G (s i'))),
        if (i', j) ∈ {r : ι × ℕ | IsUniqueTo G (lmer L (G (s r.1)) r.2) (s i)} then
          p i' / lmerMass L G s p else 0) = 0 := by
    intro i' _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right_iff]
    intro hu
    exact absurd (lmer_isInfix L (G (s i')) j) (hu.2 (s i') fun h => hne (hs h))
  rw [readLaw_real_apply hp, Finset.sum_eq_single i hoff (fun h => absurd (mem_univ i) h)]
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold unnormalizedAbundance uniqueFraction uniqueLmerCount
  rcases Nat.eq_zero_or_pos (numLmers L (G (s i))) with h0 | h0
  · simp [h0]
  · have : (numLmers L (G (s i)) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

end Law

/-- **Error of the abundance estimates.** For `n` reads `x`, abundances `p` and `q₀ > 0` with
`q₀ ≤ uniqueFraction L G (s i)` for every `i`, the `L¹` error `∑ i, |p̂_i - p'_i|` is at most
`(∑ i, |c_i / n - p'_i * q_i|) / q₀`, where `c_i = assignedReads L G s x i`,
`q_i = uniqueFraction L G (s i)`, `p̂_i = abundanceEstimate L G s x i` and
`p'_i = unnormalizedAbundance L G s p i`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1, parts (ii)
and (iii) (`p̂_i = c_i / q_i n`). -/
theorem sum_abs_abundanceEstimate_sub_le [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι]
    {L : ℕ} {G : κ → List β} {s : ι → κ} {n : ℕ} (x : Fin n → ι × ℕ) (p : ι → ℝ) {q₀ : ℝ}
    (hq₀ : 0 < q₀) (hq : ∀ i, q₀ ≤ uniqueFraction L G (s i)) :
    ∑ i, |abundanceEstimate L G s x i - unnormalizedAbundance L G s p i| ≤
      (∑ i, |(assignedReads L G s x i : ℝ) / n -
        unnormalizedAbundance L G s p i * uniqueFraction L G (s i)|) / q₀ := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hqi : 0 < uniqueFraction L G (s i) := hq₀.trans_le (hq i)
  have e : abundanceEstimate L G s x i - unnormalizedAbundance L G s p i =
      ((assignedReads L G s x i : ℝ) / n -
        unnormalizedAbundance L G s p i * uniqueFraction L G (s i)) / uniqueFraction L G (s i) := by
    rw [abundanceEstimate, div_mul_eq_div_div_swap, sub_div, mul_div_cancel_right₀ _ hqi.ne']
  rw [e, abs_div, abs_of_pos hqi]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hq₀ (hq i)

section Assignment

variable [DecidableEq β] [Fintype κ] [DecidableEq κ] {L : ℕ} {G : κ → List β} {s : ι → κ}

private def cell (L : ℕ) (G : κ → List β) (s : ι → κ) (r : ι × ℕ) : Option ι :=
  if IsUniqueTo G (lmer L (G (s r.1)) r.2) (s r.1) then some r.1 else none

private theorem cell_eq_some_iff (hs : Function.Injective s) (r : ι × ℕ) (i : ι) :
    cell L G s r = some i ↔ IsUniqueTo G (lmer L (G (s r.1)) r.2) (s i) := by
  obtain ⟨a, j⟩ := r
  constructor
  · intro h
    by_cases hu : IsUniqueTo G (lmer L (G (s a)) j) (s a)
    · simp only [cell, hu, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hu
    · simp [cell, hu] at h
  · intro hu
    have hai : a = i := by
      by_contra hne
      exact hu.2 (s a) (fun h => hne (hs h)) (lmer_isInfix L (G (s a)) j)
    subst hai
    simp [cell, hu]

private theorem assignedReads_eq [DecidableEq ι] (hs : Function.Injective s) {n : ℕ}
    (x : Fin n → ι × ℕ) (i : ι) :
    assignedReads L G s x i = #{t | cell L G s (x t) = some i} := by
  unfold assignedReads
  congr 1
  exact Finset.filter_congr fun t _ => (cell_eq_some_iff hs (x t) i).symm

end Assignment

section Minimum

variable [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι] {L : ℕ} {G : κ → List β}
  {s : ι → κ}

private theorem minUniqueFraction_pos [Nonempty ι] (hq : ∀ i, 0 < uniqueFraction L G (s i)) :
    0 < minUniqueFraction L G s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty fun i => uniqueFraction L G (s i)
  rw [minUniqueFraction, hi]
  exact hq i

private theorem minUniqueFraction_le [Nonempty ι] (i : ι) :
    minUniqueFraction L G s ≤ uniqueFraction L G (s i) :=
  Finset.inf'_le (fun i => uniqueFraction L G (s i)) (mem_univ i)

end Minimum

section Probability

variable [DecidableEq β] [Fintype κ] [DecidableEq κ] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {L : ℕ} {G : κ → List β} {s : ι → κ} {p : ι → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem one_sub_le_measureReal {S T : Set Ω} {ζ : ℝ} (hS : μ.real S ≤ ζ)
    (hST : Sᶜ ⊆ T) : 1 - ζ ≤ μ.real T := by
  have h1 : μ.real (S ∪ T) ≤ μ.real S + μ.real T := measureReal_union_le S T
  have h2 : S ∪ T = Set.univ := Set.eq_univ_of_forall fun ω => by
    by_cases h : ω ∈ S
    exacts [Or.inl h, Or.inr (hST h)]
  rw [h2, probReal_univ] at h1
  linarith

private theorem measureReal_le_sum_abs_le (hs : Function.Injective s) (hp : ∀ i, 0 ≤ p i)
    {n : ℕ} {X : Fin n → Ω → ι × ℕ} (hX : ∀ t, HasLaw (X t) (readLaw L G s p) μ)
    (hind : iIndepFun X μ) {δ ζ : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ)
    (hn : 2 * ((Fintype.card ι + 1 : ℝ) + log (1 / ζ)) / δ ^ 2 ≤ n) :
    μ.real {ω | δ ≤ ∑ i, |(assignedReads L G s (fun t => X t ω) i : ℝ) / n -
      unnormalizedAbundance L G s p i * uniqueFraction L G (s i)|} ≤ ζ := by
  classical
  let : MeasurableSpace (Option ι) := ⊤
  have : MeasurableSingletonClass (Option ι) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hcell : Measurable (cell L G s) := measurable_of_countable _
  have hY : ∀ t, HasLaw (cell L G s ∘ X t) ((readLaw L G s p).map (cell L G s)) μ :=
    fun t => (hasLaw_map hcell.aemeasurable).comp (hX t)
  have hindY : iIndepFun (fun t => cell L G s ∘ X t) μ :=
    hind.comp (fun _ => cell L G s) fun _ => hcell
  have hn' : 2 * ((Fintype.card (Option ι) : ℝ) + log (1 / ζ)) / δ ^ 2 ≤ n := by
    rw [Fintype.card_option]
    push_cast
    exact hn
  refine (measureReal_mono ?_).trans (measureReal_le_empiricalL1Dist_le_of_le hY hindY hδ hζ hn')
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hterm : ∀ i, |empFreq (fun t => (cell L G s ∘ X t) ω) (some i) -
      ((readLaw L G s p).map (cell L G s)).real {some i}| =
      |(assignedReads L G s (fun t => X t ω) i : ℝ) / n -
        unnormalizedAbundance L G s p i * uniqueFraction L G (s i)| := by
    intro i
    congr 2
    · simp only [empFreq, assignedReads_eq hs, Function.comp_apply]
    · rw [map_measureReal_apply hcell (measurableSet_singleton _)]
      have hpre : cell L G s ⁻¹' {some i} =
          {r | IsUniqueTo G (lmer L (G (s r.1)) r.2) (s i)} := by
        ext r
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact cell_eq_some_iff hs r i
      rw [hpre, readLaw_real_isUniqueTo hs hp]
  calc _ = ∑ i, |empFreq (fun t => (cell L G s ∘ X t) ω) (some i) -
        ((readLaw L G s p).map (cell L G s)).real {some i}| :=
        (Finset.sum_congr rfl fun i _ => hterm i).symm
    _ ≤ |empFreq (fun t => (cell L G s ∘ X t) ω) none -
          ((readLaw L G s p).map (cell L G s)).real {none}| +
        ∑ i, |empFreq (fun t => (cell L G s ∘ X t) ω) (some i) -
          ((readLaw L G s p).map (cell L G s)).real {some i}| :=
        le_add_of_nonneg_left (abs_nonneg _)
    _ = _ := by rw [empiricalL1Dist, Fintype.sum_option]

/-- **Every sample genome is identified (Theorem 1 (i)).** Let `s : ι → κ` be an injective
nonempty finite sample with abundances `p i > 0`, whose genomes have `uniqueFraction L G (s i) > 0`,
and let `X 0, …, X (n - 1)` be independent reads on a probability space, each with law
`readLaw L G s p`. For `ζ > 0` and
`n ≥ 2 * ((a + 1) + log (1 / ζ)) / (p'_min * q_min) ^ 2` with `a = Fintype.card ι`,
`p'_min = minUnnormalizedAbundance L G s p` and `q_min = minUniqueFraction L G s`, with
probability at least `1 - ζ` every sample genome `s i` is assigned at least one read.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1, part (i). -/
theorem measureReal_forall_assignedReads_pos [Nonempty ι] (hs : Function.Injective s)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < uniqueFraction L G (s i)) {n : ℕ}
    {X : Fin n → Ω → ι × ℕ} (hX : ∀ t, HasLaw (X t) (readLaw L G s p) μ)
    (hind : iIndepFun X μ) {ζ : ℝ} (hζ : 0 < ζ)
    (hn : 2 * ((Fintype.card ι + 1 : ℝ) + log (1 / ζ)) /
      (minUnnormalizedAbundance L G s p * minUniqueFraction L G s) ^ 2 ≤ n) :
    1 - ζ ≤ μ.real {ω | ∀ i, 0 < assignedReads L G s (fun t => X t ω) i} := by
  have hnum : ∀ i, (0 : ℝ) < numLmers L (G (s i)) := by
    intro i
    rcases Nat.eq_zero_or_pos (numLmers L (G (s i))) with h | h
    · have hqi := hq i
      rw [uniqueFraction, h, Nat.cast_zero, div_zero] at hqi
      exact absurd hqi (lt_irrefl 0)
    · exact_mod_cast h
  have hZ : 0 < lmerMass L G s p :=
    Finset.sum_pos (fun i _ => mul_pos (hp i) (hnum i)) univ_nonempty
  have hp' : ∀ i, 0 < unnormalizedAbundance L G s p i :=
    fun i => div_pos (mul_pos (hp i) (hnum i)) hZ
  have hpmin : 0 < minUnnormalizedAbundance L G s p := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' univ_nonempty (unnormalizedAbundance L G s p)
    rw [minUnnormalizedAbundance, hi]
    exact hp' i
  have hq₀ := minUniqueFraction_pos hq
  have hbad := measureReal_le_sum_abs_le hs (fun i => (hp i).le) hX hind (mul_pos hpmin hq₀) hζ hn
  refine one_sub_le_measureReal hbad ?_
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  intro i
  have h1 : |(assignedReads L G s (fun t => X t ω) i : ℝ) / n -
      unnormalizedAbundance L G s p i * uniqueFraction L G (s i)| ≤
      ∑ i, |(assignedReads L G s (fun t => X t ω) i : ℝ) / n -
        unnormalizedAbundance L G s p i * uniqueFraction L G (s i)| :=
    Finset.single_le_sum (f := fun i => |(assignedReads L G s (fun t => X t ω) i : ℝ) / n -
      unnormalizedAbundance L G s p i * uniqueFraction L G (s i)|)
      (fun i _ => abs_nonneg _) (mem_univ i)
  have h2 : minUnnormalizedAbundance L G s p * minUniqueFraction L G s ≤
      unnormalizedAbundance L G s p i * uniqueFraction L G (s i) :=
    mul_le_mul (Finset.inf'_le _ (mem_univ i)) (minUniqueFraction_le i) hq₀.le (hp' i).le
  by_contra h0
  have hc : assignedReads L G s (fun t => X t ω) i = 0 := by omega
  rw [hc, Nat.cast_zero, zero_div, zero_sub, abs_neg,
    abs_of_pos (mul_pos (hp' i) (hq i))] at h1
  linarith

/-- **Sample size for an L¹ error at most ε (Theorem 1 (ii)).** Let `s : ι → κ` be an injective
nonempty finite sample with abundances `p i ≥ 0`, whose genomes have
`uniqueFraction L G (s i) > 0`, and let `X 0, …, X (n - 1)` be independent reads on a probability
space, each with law `readLaw L G s p`. For `ε > 0`, `ζ > 0` and
`n ≥ 2 * ((a + 1) + log (1 / ζ)) / (ε * q_min) ^ 2` with `a = Fintype.card ι` and
`q_min = minUniqueFraction L G s`, with probability at least `1 - ζ` the estimates satisfy
`∑ i, |p̂_i - p'_i| ≤ ε`, where `p̂_i = abundanceEstimate` and `p'_i = unnormalizedAbundance`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1, part (ii). -/
theorem measureReal_sum_abs_abundanceEstimate_sub_le [Nonempty ι] (hs : Function.Injective s)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < uniqueFraction L G (s i)) {n : ℕ}
    {X : Fin n → Ω → ι × ℕ} (hX : ∀ t, HasLaw (X t) (readLaw L G s p) μ)
    (hind : iIndepFun X μ) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hn : 2 * ((Fintype.card ι + 1 : ℝ) + log (1 / ζ)) / (ε * minUniqueFraction L G s) ^ 2 ≤ n) :
    1 - ζ ≤ μ.real {ω | ∑ i, |abundanceEstimate L G s (fun t => X t ω) i -
      unnormalizedAbundance L G s p i| ≤ ε} := by
  have hq₀ := minUniqueFraction_pos hq
  have hbad := measureReal_le_sum_abs_le hs hp hX hind (mul_pos hε hq₀) hζ hn
  refine one_sub_le_measureReal hbad ?_
  intro ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
  refine (sum_abs_abundanceEstimate_sub_le _ p hq₀ minUniqueFraction_le).trans ?_
  rw [div_le_iff₀ hq₀]
  exact hω.le

/-- **Error bound for a given number of reads (Theorem 1 (iii)).** Let `s : ι → κ` be an
injective nonempty finite sample with abundances `p i ≥ 0`, whose genomes have
`uniqueFraction L G (s i) > 0`, and let `X 0, …, X (n - 1)` be `n ≥ 1` independent reads on a
probability space, each with law `readLaw L G s p`. For `0 < ζ ≤ 1`, with probability at least
`1 - ζ` the estimates satisfy
`∑ i, |p̂_i - p'_i| ≤ √(2 * (log (1 / ζ) + (a + 1)) / (n * q_min ^ 2))`, where
`a = Fintype.card ι` and `q_min = minUniqueFraction L G s`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1, part (iii). -/
theorem measureReal_sum_abs_abundanceEstimate_sub_le_sqrt [Nonempty ι]
    (hs : Function.Injective s) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < uniqueFraction L G (s i))
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ι × ℕ} (hX : ∀ t, HasLaw (X t) (readLaw L G s p) μ)
    (hind : iIndepFun X μ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    1 - ζ ≤ μ.real {ω | ∑ i, |abundanceEstimate L G s (fun t => X t ω) i -
      unnormalizedAbundance L G s p i| ≤
        √(2 * (log (1 / ζ) + (Fintype.card ι + 1)) / (n * minUniqueFraction L G s ^ 2))} := by
  have hq₀ := minUniqueFraction_pos hq
  have hlog : 0 ≤ log (1 / ζ) := log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < log (1 / ζ) + (Fintype.card ι + 1) := by positivity
  have hrad : 0 < 2 * (log (1 / ζ) + (Fintype.card ι + 1)) / (n * minUniqueFraction L G s ^ 2) :=
    by positivity
  refine measureReal_sum_abs_abundanceEstimate_sub_le hs hp hq hX hind (Real.sqrt_pos.2 hrad) hζ
    (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt hrad.le]
  field_simp
  ring

/-- **Sample-size bound for unique-L-mer abundance estimation (Theorem 1).** Let `s : ι → κ` be
an injective nonempty finite sample of reference genomes `G` with abundances `p i > 0`, whose
genomes have `uniqueFraction L G (s i) > 0`, and let `X 0, …, X (n - 1)` be independent reads on
a probability space, each with law `readLaw L G s p`. Write `a = Fintype.card ι`,
`p'_min = minUnnormalizedAbundance L G s p` and `q_min = minUniqueFraction L G s`. Then for
`0 < ζ < 1`:

1. if `n ≥ 2 * ((a + 1) + log (1 / ζ)) / (p'_min * q_min) ^ 2`, then with probability at least
   `1 - ζ` every sample genome is assigned at least one read;
2. for every `ε > 0` with `n ≥ 2 * ((a + 1) + log (1 / ζ)) / (ε * q_min) ^ 2`, with probability
   at least `1 - ζ`, `∑ i, |p̂_i - p'_i| ≤ ε`;
3. if `n > 0`, then with probability at least `1 - ζ`,
   `∑ i, |p̂_i - p'_i| ≤ √(2 * (log (1 / ζ) + (a + 1)) / (n * q_min ^ 2))`.

Here `p̂_i = abundanceEstimate` and `p'_i = unnormalizedAbundance`.

Source: K. Zhu et al., *Strain level microbial detection and quantification with applications to
single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, “When to use unique
substrings—the error free case”, Theorem 1, parts (i)–(iii). -/
theorem sampleSizeBound [Nonempty ι] (hs : Function.Injective s) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < uniqueFraction L G (s i)) {n : ℕ} {X : Fin n → Ω → ι × ℕ}
    (hX : ∀ t, HasLaw (X t) (readLaw L G s p) μ) (hind : iIndepFun X μ) {ζ : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ < 1) :
    (2 * ((Fintype.card ι + 1 : ℝ) + log (1 / ζ)) /
        (minUnnormalizedAbundance L G s p * minUniqueFraction L G s) ^ 2 ≤ n →
      1 - ζ ≤ μ.real {ω | ∀ i, 0 < assignedReads L G s (fun t => X t ω) i}) ∧
    (∀ ε > 0, 2 * ((Fintype.card ι + 1 : ℝ) + log (1 / ζ)) / (ε * minUniqueFraction L G s) ^ 2 ≤
        n → 1 - ζ ≤ μ.real {ω | ∑ i, |abundanceEstimate L G s (fun t => X t ω) i -
          unnormalizedAbundance L G s p i| ≤ ε}) ∧
    (0 < n → 1 - ζ ≤ μ.real {ω | ∑ i, |abundanceEstimate L G s (fun t => X t ω) i -
      unnormalizedAbundance L G s p i| ≤
        √(2 * (log (1 / ζ) + (Fintype.card ι + 1)) / (n * minUniqueFraction L G s ^ 2))}) :=
  ⟨measureReal_forall_assignedReads_pos hs hp hq hX hind hζ,
    fun _ hε => measureReal_sum_abs_abundanceEstimate_sub_le hs (fun i => (hp i).le) hq hX hind
      hε hζ,
    fun hn => measureReal_sum_abs_abundanceEstimate_sub_le_sqrt hs (fun i => (hp i).le) hq hn hX
      hind hζ hζ1.le⟩

end Probability

end Domains.Biology.ComputationalBiology.UniqueLmerAbundance
