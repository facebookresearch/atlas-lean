/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial

/-!
# Nucleotide-context null model for cancer driver genes

MutPanning (Dietlein et al. 2020) tests a gene `g` for driver mutations by comparing the
number and the positions of its nonsynonymous somatic mutations with a passenger (null) model.
The candidate mutations of the gene are indexed by a finite type `ι`: a position of the gene
together with one of the base substitutions possible there, restricted to those that change
the protein. Each `i : ι` has a context-dependent mutability `λ i > 0`, and the observed data
are the count vector `v : ι → ℕ` of nonsynonymous mutations, with total `n = ∑ᵢ vᵢ`.

Under the null hypothesis that all mutations of the gene are passengers, the probability of
the data factorizes into a regional and a positional term (Eq. (1) of the source),

`P(n, v ∣ s; λ) = P(n ∣ s) · P(v ∣ n; λ)`,

where `P(n ∣ s)` is the law of the nonsynonymous count given the gene's synonymous count `s`,
calibrated to the gene's megabase-scale background mutation rate, and `P(v ∣ n; λ)` is the
multinomial law that places the `n` mutations on the candidate mutations with probabilities
`λ i / ∑ⱼ λ j`.

The mutability of a position is a composite likelihood: the product of a factor for its base
substitution type and one factor for each flanking nucleotide in a window around it, each a
ratio of an observed to a flat-distribution mutation count.

## Main definitions

* `Mutability ι`: positive context-dependent mutability scores of the candidate mutations.
* `positionalProb m n v`: the positional term `P(v ∣ n; λ)`.
* `nullLaw q m`: the joint null law of the count vector, with regional term `q = P(· ∣ s)`.
* `extremeSet q m v₀`: the count vectors that have at least as many mutations as `v₀` and a
  strictly smaller joint null probability.
* `scenarioFraction q m v₀ sims k`: the fraction of the first `k` simulated scenarios that lie
  in `extremeSet q m v₀`.
* `typeLikelihood`, `flankLikelihood`, `compositeLikelihood`: the composite likelihood model of
  context-dependent mutability.

## Main results

* `positionalProb_eq`, `sum_positionalProb`, `positionalProb_pos`: explicit form,
  normalization and positivity of the positional term.
* `positionalProb_eq_of_proportional`: only relative mutabilities matter.
* `mul_positionalProb_add_single`, `positionalProb_add_single_lt`: adding the next mutation at
  `i` rather than `j` changes the positional probability by the factor
  `(λ i / (uᵢ + 1)) / (λ j / (uⱼ + 1))`, so at two positions hit equally often a mutation at the
  less mutable one is less probable.
* `cond_measureReal_eq_positionalProb`: independent Poisson passenger counts with rates
  proportional to the mutabilities, conditioned on their total, have the positional law.
* `nullLaw_apply`, `nullLaw_toReal`: the factorization (Eq. (1)) of the joint null law.
* `map_sum_nullLaw`, `nullLaw_toReal_div`: the regional term is the law of the total count, and
  the positional term is the conditional law of the counts given the total.
* `scenarioFraction_eq_card`: the simulated fraction counts the extreme scenarios.
* `sum_typeLikelihood`, `sum_mul_flankLikelihood`, `compositeLikelihood_update`,
  `compositeLikelihood_of_flat`: normalization (the type ratios average to one, the
  reference-weighted flanking ratios sum to one) and multiplicative separability of the
  composite likelihood.

## References

* F. Dietlein, D. Weghorn, A. Taylor-Weiner, A. Richters, B. Reardon, D. Liu, E. S. Lander,
  E. M. Van Allen and S. R. Sunyaev, *Identification of cancer driver genes based on nucleotide
  context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes
  in cancer" (Eq. (1)) and "Context-dependent mutability of genomic positions", and Online
  Methods, "Statistical analyses to identify driver genes",
  https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Domains.Biology.CancerGenomics.NucleotideContext

variable {ι : Type*} [Fintype ι]

/-- **Context-dependent mutabilities of a gene's candidate mutations.** A family of scores
`λ i > 0`, one for each candidate mutation `i : ι` of a gene (a position together with a base
substitution possible there), measuring how likely a passenger mutation hits `i` given the
surrounding nucleotide context. Only ratios of scores matter: the positional term places
mutations with probabilities `λ i / ∑ⱼ λ j` (`positionalProb_eq_of_proportional`).

Source: F. Dietlein et al., *Identification of cancer driver genes based on nucleotide
context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in
cancer", and Online Methods, "Statistical analyses to identify driver genes",
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
structure Mutability (ι : Type*) where
  /-- The mutability score `λ i` of the candidate mutation `i`. -/
  score : ι → ℝ
  /-- Every mutability score is positive. -/
  score_pos : ∀ i, 0 < score i

/-- **Positional term of the nucleotide-context null model.** For mutabilities `λ` on the
candidate mutations `ι` of a gene, a number `n` of nonsynonymous mutations and a count vector
`v : ι → ℕ`, the probability `P(v ∣ n; λ)` that `n` passenger mutations, placed independently
on candidate mutation `i` with probability `λ i / Λ`, `Λ = ∑ⱼ λ j`, produce the counts `v`:
the multinomial mass

`P(v ∣ n; λ) = n! / ∏ᵢ vᵢ! · ∏ᵢ (λ i / Λ) ^ vᵢ` if `∑ᵢ vᵢ = n`, and `0` otherwise

(`positionalProb_eq`, `positionalProb_of_sum_ne`). For a gene with at least one candidate
mutation the masses over the count vectors with total `n` sum to `1` (`sum_positionalProb`).

Source: F. Dietlein et al., *Identification of cancer driver genes based on nucleotide
context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in
cancer" (second factor of Eq. (1)), and Online Methods, "Statistical analyses to identify driver
genes" (multinomial distribution proportional to the composite likelihood scores),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
noncomputable def positionalProb (m : Mutability ι) (n : ℕ) (v : ι → ℕ) : ℝ :=
  multinomialReal n (fun i => m.score i / ∑ j, m.score j) v

/-- The total mutability `Λ = ∑ⱼ λ j` of a gene with at least one candidate mutation is
positive. -/
private lemma sum_score_pos [Nonempty ι] (m : Mutability ι) : 0 < ∑ j, m.score j :=
  Finset.sum_pos (fun j _ => m.score_pos j) Finset.univ_nonempty

/-- **Positional term off the simplex.** For mutabilities `λ`, a number `n` and a count vector
`v` whose total `∑ᵢ vᵢ` differs from `n`, the positional probability `P(v ∣ n; λ)` is `0`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_of_sum_ne (m : Mutability ι) {n : ℕ} {v : ι → ℕ} (h : ∑ i, v i ≠ n) :
    positionalProb m n v = 0 :=
  multinomialReal_of_sum_ne h

/-- **Explicit positional probability.** For mutabilities `λ` with total `Λ = ∑ⱼ λ j` and a
count vector `v` with `∑ᵢ vᵢ = n`,

`P(v ∣ n; λ) = n! / ∏ᵢ vᵢ! · ∏ᵢ λ i ^ vᵢ / Λ ^ n`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_eq (m : Mutability ι) {n : ℕ} {v : ι → ℕ} (h : ∑ i, v i = n) :
    positionalProb m n v = (n.factorial : ℝ) / (∏ i, ((v i).factorial : ℝ)) *
      (∏ i, m.score i ^ v i) / (∑ j, m.score j) ^ n := by
  rw [positionalProb, multinomialReal_eq_factorial_div h]
  simp only [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, h]
  ring

/-- **The positional term is nonnegative.** For mutabilities `λ`, every number `n` and every
count vector `v`, `0 ≤ P(v ∣ n; λ)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_nonneg (m : Mutability ι) (n : ℕ) (v : ι → ℕ) :
    0 ≤ positionalProb m n v :=
  multinomialReal_nonneg (fun i => div_nonneg (m.score_pos i).le
    (Finset.sum_nonneg fun j _ => (m.score_pos j).le)) v

/-- **The positional term is positive on the simplex.** For mutabilities `λ` (all positive)
and a count vector `v` with `∑ᵢ vᵢ = n`, `0 < P(v ∣ n; λ)`: every placement of the `n`
mutations is possible under the null model.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_pos [Nonempty ι] (m : Mutability ι) {n : ℕ} {v : ι → ℕ}
    (h : ∑ i, v i = n) : 0 < positionalProb m n v := by
  rw [positionalProb_eq m h]
  have h1 : (0 : ℝ) < ∏ i, ((v i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  have h2 : (0 : ℝ) < ∏ i, m.score i ^ v i :=
    Finset.prod_pos fun i _ => pow_pos (m.score_pos i) _
  have h3 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h4 := pow_pos (sum_score_pos m) n
  positivity

section Support

variable [DecidableEq ι]

/-- **Normalization of the positional term.** For a gene with at least one candidate mutation,
mutabilities `λ` and every number `n`, the positional probabilities of the count vectors with
total `n` sum to one: `∑_{v : ∑ᵢ vᵢ = n} P(v ∣ n; λ) = 1`, the sum running over the finite set
`piAntidiag univ n` of such count vectors.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem sum_positionalProb [Nonempty ι] (m : Mutability ι) (n : ℕ) :
    ∑ v ∈ piAntidiag univ n, positionalProb m n v = 1 :=
  sum_multinomialReal (by rw [← Finset.sum_div, div_self (sum_score_pos m).ne'])

/-- **Single passenger mutation.** For mutabilities `λ` with total `Λ = ∑ⱼ λ j` and a candidate
mutation `i`, the probability that a single passenger mutation hits `i` is `λ i / Λ`:
`P(eᵢ ∣ 1; λ) = λ i / Λ`, where `eᵢ = Pi.single i 1` is the count vector with one mutation at
`i`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_single (m : Mutability ι) (i : ι) :
    positionalProb m 1 (Pi.single i 1) = m.score i / ∑ j, m.score j := by
  rw [positionalProb_eq m (Fintype.sum_pi_single' i 1)]
  have hf : ∏ k, (((Pi.single i 1 : ι → ℕ) k).factorial : ℝ) = 1 :=
    Finset.prod_eq_one fun k _ => by
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
  have hp : ∏ k, m.score k ^ (Pi.single i 1 : ι → ℕ) k = m.score i := by
    rw [Fintype.prod_eq_single i fun k hk => by simp [hk]]
    simp
  rw [hf, hp]
  simp

/-- The count vector `u + eᵢ` multiplied by `uᵢ + 1`: the helper identity behind
`mul_positionalProb_add_single`. -/
private lemma mul_positionalProb_add_single_aux (m : Mutability ι) {n : ℕ} {u : ι → ℕ}
    (hu : ∑ k, u k = n) (i : ι) :
    ((u i : ℝ) + 1) * positionalProb m (n + 1) (u + Pi.single i 1) =
      ((n + 1).factorial : ℝ) / (∏ k, ((u k).factorial : ℝ)) * (∏ k, m.score k ^ u k) *
        m.score i / (∑ j, m.score j) ^ (n + 1) := by
  have hs : ∑ k, (u + Pi.single i 1 : ι → ℕ) k = n + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', hu]
  rw [positionalProb_eq m hs]
  have hcompl : ∀ k ∈ ({i}ᶜ : Finset ι), (u + Pi.single i 1 : ι → ℕ) k = u k := fun k hk => by
    have hki : k ≠ i := by simpa using hk
    simp [hki]
  have hfac : ∏ k, (((u + Pi.single i 1 : ι → ℕ) k).factorial : ℝ) =
      ((u i : ℝ) + 1) * ((u i).factorial : ℝ) * ∏ k ∈ ({i}ᶜ : Finset ι), ((u k).factorial : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl fun k hk => by rw [hcompl k hk]]
    simp [Nat.factorial_succ]
  have hfac' : ∏ k, ((u k).factorial : ℝ) =
      ((u i).factorial : ℝ) * ∏ k ∈ ({i}ᶜ : Finset ι), ((u k).factorial : ℝ) :=
    Fintype.prod_eq_mul_prod_compl i _
  have hpow : ∏ k, m.score k ^ (u + Pi.single i 1 : ι → ℕ) k =
      m.score i ^ (u i) * m.score i * ∏ k ∈ ({i}ᶜ : Finset ι), m.score k ^ u k := by
    rw [Fintype.prod_eq_mul_prod_compl i, Finset.prod_congr rfl fun k hk => by rw [hcompl k hk]]
    simp [pow_succ]
  have hpow' : ∏ k, m.score k ^ u k =
      m.score i ^ (u i) * ∏ k ∈ ({i}ᶜ : Finset ι), m.score k ^ u k :=
    Fintype.prod_eq_mul_prod_compl i _
  rw [hfac, hfac', hpow, hpow']
  have h1 : ((u i : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((u i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ∏ k ∈ ({i}ᶜ : Finset ι), ((u k).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-- **Moving one mutation between positions.** For mutabilities `λ`, a count vector `u` with
`∑ₖ uₖ = n` and candidate mutations `i`, `j`, adding one more mutation at `i` or at `j` gives

`(uᵢ + 1) · λ j · P(u + eᵢ ∣ n + 1; λ) = (uⱼ + 1) · λ i · P(u + eⱼ ∣ n + 1; λ)`,

where `eₖ = Pi.single k 1`. Thus the positional probabilities of the two configurations are in
the ratio `(λ i / (uᵢ + 1)) : (λ j / (uⱼ + 1))`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem mul_positionalProb_add_single (m : Mutability ι) {n : ℕ} {u : ι → ℕ}
    (hu : ∑ k, u k = n) (i j : ι) :
    ((u i : ℝ) + 1) * m.score j * positionalProb m (n + 1) (u + Pi.single i 1) =
      ((u j : ℝ) + 1) * m.score i * positionalProb m (n + 1) (u + Pi.single j 1) := by
  have hi := mul_positionalProb_add_single_aux m hu i
  have hj := mul_positionalProb_add_single_aux m hu j
  calc ((u i : ℝ) + 1) * m.score j * positionalProb m (n + 1) (u + Pi.single i 1)
      = m.score j * (((u i : ℝ) + 1) * positionalProb m (n + 1) (u + Pi.single i 1)) := by ring
    _ = m.score i * (((u j : ℝ) + 1) * positionalProb m (n + 1) (u + Pi.single j 1)) := by
        rw [hi, hj]; ring
    _ = ((u j : ℝ) + 1) * m.score i * positionalProb m (n + 1) (u + Pi.single j 1) := by ring

/-- **A mutation at a less mutable position is less probable.** For mutabilities `λ` on a
gene, a count vector `u` with `∑ₖ uₖ = n` and candidate mutations `i`, `j` that `u` hits equally
often (`uᵢ = uⱼ`, for instance both unmutated), if `λ i < λ j` then placing the additional
mutation at `i` gives a strictly smaller positional probability than placing it at `j`:
`P(u + eᵢ ∣ n + 1; λ) < P(u + eⱼ ∣ n + 1; λ)`, where `eₖ = Pi.single k 1`. In this sense a
mutation at a low-mutability ("unusual") nucleotide context is improbable for a passenger.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", and Discussion, https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem positionalProb_add_single_lt [Nonempty ι] (m : Mutability ι) {n : ℕ} {u : ι → ℕ}
    (hu : ∑ k, u k = n) {i j : ι} (huij : u i = u j) (hlt : m.score i < m.score j) :
    positionalProb m (n + 1) (u + Pi.single i 1) <
      positionalProb m (n + 1) (u + Pi.single j 1) := by
  have h := mul_positionalProb_add_single m hu i j
  rw [huij] at h
  have hc : (0 : ℝ) < (u j : ℝ) + 1 := by positivity
  have hs : ∑ k, (u + Pi.single j 1 : ι → ℕ) k = n + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', hu]
  have hPj := positionalProb_pos m hs
  have hsj := m.score_pos j
  have key : m.score j * positionalProb m (n + 1) (u + Pi.single i 1) =
      m.score i * positionalProb m (n + 1) (u + Pi.single j 1) := by
    have h' := mul_left_cancel₀ hc.ne' (by linarith [h] : ((u j : ℝ) + 1) *
      (m.score j * positionalProb m (n + 1) (u + Pi.single i 1)) =
        ((u j : ℝ) + 1) * (m.score i * positionalProb m (n + 1) (u + Pi.single j 1)))
    exact h'
  nlinarith

end Support

/-- **Only relative mutabilities matter.** If two mutability families on the same candidate
mutations are proportional, `λ' i = c · λ i` for all `i` with a constant `c ≠ 0`, then their
positional terms agree: `P(v ∣ n; λ') = P(v ∣ n; λ)` for every `n` and every count vector `v`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (likelihood scores relative to a flat mutation
distribution), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem positionalProb_eq_of_proportional (m m' : Mutability ι) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ i, m'.score i = c * m.score i) (n : ℕ) (v : ι → ℕ) :
    positionalProb m' n v = positionalProb m n v := by
  have hfun : (fun i => m'.score i / ∑ j, m'.score j) = fun i => m.score i / ∑ j, m.score j := by
    funext i
    simp only [h, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc
  simp only [positionalProb, hfun]

/-- **Flat mutabilities.** If every candidate mutation of a gene with `|ι|` candidate mutations
has the same mutability `c > 0`, the positional term only counts placements:
`P(v ∣ n; λ) = n! / ∏ᵢ vᵢ! / |ι| ^ n` for every count vector `v` with `∑ᵢ vᵢ = n`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (comparison with a flat mutation distribution),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem positionalProb_of_score_eq (m : Mutability ι) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, m.score i = c) {n : ℕ} {v : ι → ℕ} (hv : ∑ i, v i = n) :
    positionalProb m n v =
      (n.factorial : ℝ) / (∏ i, ((v i).factorial : ℝ)) / (Fintype.card ι : ℝ) ^ n := by
  rw [positionalProb_eq m hv]
  simp only [h, prod_pow_eq_pow_sum, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_pow]
  have : c ^ n ≠ 0 := pow_ne_zero _ hc.ne'
  field_simp

/-- **Poisson origin of the positional term.** Let `Xᵢ`, `i ∈ ι`, be measurable independent
Poisson counts of passenger mutations with rates `c · λ i` proportional to the mutabilities
`λ` of a gene with at least one candidate mutation, `c > 0`. Given their total `∑ᵢ Xᵢ = n`, the
count vector has the positional law: `P(X = v ∣ ∑ᵢ Xᵢ = n) = P(v ∣ n; λ)` for every count vector
`v`. This is the factorization of the null probability into the law of the total and the
positional term.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (Eq. (1)), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem cond_measureReal_eq_positionalProb [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : Mutability ι) {c : ℝ} (hc : 0 < c) {X : ι → Ω → ℕ}
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, HasLaw (X i) (poissonMeasure (c * m.score i).toNNReal) μ)
    (hind : iIndepFun X μ) (n : ℕ) (v : ι → ℕ) :
    (μ[|{ω | ∑ i, X i ω = n}]).real {ω | ∀ i, X i ω = v i} = positionalProb m n v := by
  have hcoe : ∀ i, (((c * m.score i).toNNReal : ℝ≥0) : ℝ) = c * m.score i := fun i =>
    Real.coe_toNNReal _ (mul_pos hc (m.score_pos i)).le
  have hr : 0 < ∑ i, (c * m.score i).toNNReal := by
    have : (0 : ℝ) < ∑ i, (((c * m.score i).toNNReal : ℝ≥0) : ℝ) := by
      simp only [hcoe]
      exact Finset.sum_pos (fun i _ => mul_pos hc (m.score_pos i)) Finset.univ_nonempty
    exact_mod_cast this
  rw [cond_measureReal_eq_multinomialReal hXm hX hind hr n v, positionalProb]
  congr 1
  funext i
  simp only [hcoe, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc.ne'

/-- A mass function whose mass sits where `g` takes the value `b` has image `pure b` under
`g`. -/
private lemma map_eq_pure_of_apply_eq_zero {α β : Type*} (p : PMF α) (g : α → β) (b : β)
    (h : ∀ a, g a ≠ b → p a = 0) : p.map g = PMF.pure b := by
  ext c
  rw [PMF.map_apply, PMF.pure_apply]
  split_ifs with hc
  · subst hc
    rw [← p.tsum_coe]
    refine tsum_congr fun a => ?_
    split_ifs with ha
    · rfl
    · exact (h a fun h' => ha h'.symm).symm
  · refine tsum_eq_zero_iff.2 fun a => ?_
    split_ifs with ha
    · exact h a fun h' => hc (ha.trans h')
    · rfl

section NullLaw

variable [DecidableEq ι] [Nonempty ι]

/-- **Joint null law of a gene's nonsynonymous mutations.** For a regional law `q` on `ℕ`
(the law `P(n ∣ s)` of the number of nonsynonymous mutations given the gene's synonymous count
`s`, calibrated to its regional background rate) and mutabilities `λ` on the candidate
mutations of a gene with at least one candidate mutation, the law of the count vector of
passenger mutations: draw the total `n` from `q`, then place the `n` mutations by the
multinomial law with probabilities `λ i / ∑ⱼ λ j`. Its mass at a count vector `v` with
`n = ∑ᵢ vᵢ` is the product of Eq. (1) of the source,

`P(n, v ∣ s; λ) = P(n ∣ s) · P(v ∣ n; λ)` (`nullLaw_apply`, `nullLaw_toReal`).

The regional law is arbitrary; the source takes a Poisson law whose rate is drawn from a law
depending on `s`.

Source: F. Dietlein et al., *Identification of cancer driver genes based on nucleotide
context*, Nat. Genet. 52 (2020), 208–218, Results, "A framework for identifying driver genes in
cancer" (Eq. (1)), and Online Methods, "Statistical analyses to identify driver genes",
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
noncomputable def nullLaw (q : PMF ℕ) (m : Mutability ι) : PMF (ι → ℕ) :=
  q.bind fun n => multinomial n (fun i => m.score i / ∑ j, m.score j)
    (fun i => div_nonneg (m.score_pos i).le (Finset.sum_nonneg fun j _ => (m.score_pos j).le))
    (by
      rw [← Finset.sum_div, div_self
        (Finset.sum_pos (fun j _ => m.score_pos j) Finset.univ_nonempty).ne'])

/-- **Factorization of the joint null probability.** For a regional law `q` on `ℕ`
and mutabilities `λ`, the joint null probability of a count vector `v` with total
`n = ∑ᵢ vᵢ` is the product of the regional and the positional term:
`P(n, v ∣ s; λ) = q(n) · P(v ∣ n; λ)`, Eq. (1) of the source.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (Eq. (1)), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem nullLaw_apply (q : PMF ℕ) (m : Mutability ι) (v : ι → ℕ) :
    nullLaw q m v = q (∑ i, v i) * ENNReal.ofReal (positionalProb m (∑ i, v i) v) := by
  rw [nullLaw, PMF.bind_apply, tsum_eq_single (∑ i, v i)]
  · rfl
  · intro n hn
    rw [multinomial_apply, multinomialReal_of_sum_ne fun h => hn h.symm, ENNReal.ofReal_zero,
      mul_zero]

/-- **Real form of the null-probability factorization.** For a regional law `q` on `ℕ` and
mutabilities `λ`, the joint null probability of a count vector `v` with `n = ∑ᵢ vᵢ`, as a real
number, is `q(n) · P(v ∣ n; λ)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (Eq. (1)), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem nullLaw_toReal (q : PMF ℕ) (m : Mutability ι) (v : ι → ℕ) :
    (nullLaw q m v).toReal = (q (∑ i, v i)).toReal * positionalProb m (∑ i, v i) v := by
  rw [nullLaw_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal (positionalProb_nonneg m _ v)]

/-- **The regional term is the law of the total count.** For a regional law `q` on `ℕ` and
mutabilities `λ`, the total number `∑ᵢ vᵢ` of mutations of a count vector `v` drawn from the
joint null law has law `q`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (first factor of Eq. (1)),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem map_sum_nullLaw (q : PMF ℕ) (m : Mutability ι) :
    (nullLaw q m).map (fun v => ∑ i, v i) = q := by
  rw [nullLaw, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure q]
  congr 1
  funext n
  exact map_eq_pure_of_apply_eq_zero _ _ _ fun a ha => by
    rw [multinomial_apply, multinomialReal_of_sum_ne ha, ENNReal.ofReal_zero]

/-- **The positional term is the conditional law given the total.** For a regional law `q` on
`ℕ`, mutabilities `λ` and a count vector `v` whose total `n = ∑ᵢ vᵢ` has `q(n) ≠ 0`, the
conditional null probability of `v` given the total is the positional term:
`P(n, v ∣ s; λ) / q(n) = P(v ∣ n; λ)`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (Eq. (1)), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem nullLaw_toReal_div (q : PMF ℕ) (m : Mutability ι) {v : ι → ℕ}
    (hq : q (∑ i, v i) ≠ 0) :
    (nullLaw q m v).toReal / (q (∑ i, v i)).toReal = positionalProb m (∑ i, v i) v := by
  have hq' : (q (∑ i, v i)).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hq, PMF.apply_ne_top _ _⟩
  rw [nullLaw_toReal, mul_div_cancel_left₀ _ hq']

/-- **Scenarios at least as extreme as the observed data.** For a regional law `q` on `ℕ`,
mutabilities `λ` and an observed count vector `v₀` with `n₀ = ∑ᵢ v₀ᵢ` mutations, the count
vectors `v` that have at least as many mutations, `n₀ ≤ ∑ᵢ vᵢ`, and a strictly smaller joint
null probability, `P(v) < P(v₀)`, where `P = nullLaw q m` is the joint null law. Simulated
scenarios in this set count towards the gene's `p`-value.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
def extremeSet (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ) : Set (ι → ℕ) :=
  {v | ∑ i, v₀ i ≤ ∑ i, v i ∧ nullLaw q m v < nullLaw q m v₀}

/-- **Fraction of extreme simulated scenarios.** For a regional law `q` on `ℕ`, mutabilities
`λ`, an observed count vector `v₀`, a sequence `sims : ℕ → ι → ℕ` of simulated scenarios
(count vectors) and a number `k`, the fraction of the first `k` scenarios `sims 0, …,
sims (k - 1)` that have at least as many mutations as `v₀` and a strictly smaller joint null
probability (`extremeSet q m v₀`):

`#{j < k : sims j ∈ extremeSet q m v₀} / k`,

written as the sum of the indicators of the set; it is `0` for `k = 0`. For pairwise
independent scenarios, each distributed as the null law, it converges almost surely to the
gene's `p`-value (`NucleotideContextPValue.tendsto_scenarioFraction`).

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer", and Online Methods, "Statistical analyses to identify
driver genes" (Monte Carlo simulation), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
noncomputable def scenarioFraction (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ)
    (sims : ℕ → ι → ℕ) (k : ℕ) : ℝ :=
  (∑ j ∈ range k, (extremeSet q m v₀).indicator (fun _ => (1 : ℝ)) (sims j)) / k

/-- **The simulated fraction counts extreme scenarios.** For a regional law `q`, mutabilities
`λ`, an observed count vector `v₀`, simulated scenarios `sims` and a number `k`, the simulated
fraction is the number of indices `j < k` whose scenario `sims j` has at least `∑ᵢ v₀ᵢ`
mutations and a strictly smaller joint null probability than `v₀`, divided by `k`:
`#{j < k : sims j ∈ extremeSet q m v₀} / k`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "A framework for
identifying driver genes in cancer" (fraction of random scenarios),
https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem scenarioFraction_eq_card (q : PMF ℕ) (m : Mutability ι) (v₀ : ι → ℕ)
    (sims : ℕ → ι → ℕ) (k : ℕ) [DecidablePred (· ∈ extremeSet q m v₀)] :
    scenarioFraction q m v₀ sims k =
      (#{j ∈ range k | sims j ∈ extremeSet q m v₀} : ℝ) / k := by
  rw [scenarioFraction, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : sims j ∈ extremeSet q m v₀ <;> simp [hj]

end NullLaw

section CompositeLikelihood

variable {T W N : Type*}

/-- **Substitution-type likelihood ratio.** For a finite set `T` of base substitution types
(`|T| = 6` in the source: C>A, C>G, C>T, T>A, T>C, T>G) and the counts `v_t` of mutations of
each type in a cluster of samples, the ratio of the observed count of type `t` to its count
under equal frequencies of all types,

`λ_t = v_t / (|v| / |T|)`, `|v| = ∑_s v_s`.

With no mutations at all (`|v| = 0`) the formula divides by `0`, and Lean's convention gives
`λ_t = 0`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
noncomputable def typeLikelihood [Fintype T] (vtype : T → ℕ) (t : T) : ℝ :=
  vtype t / ((∑ s, vtype s : ℝ) / Fintype.card T)

/-- **Flanking-nucleotide likelihood ratio.** For base substitution types `T` with reference
nucleotide `ref t : N` (C for the C>· types, T for the T>· types), window offsets `W` around
the mutated base, mutation counts `vtype t` per type, the counts `vseq t p n` of mutations of
type `t` with nucleotide `n` at offset `p`, and the frequency `fref n₀ p n` of nucleotide `n`
at offset `p` around nucleotide `n₀` in the exome, the ratio of the observed count to the count
expected if mutations were spread uniformly over the exome,

`λ_{t,p,n} = vseq t p n / (vtype t · fref (ref t) p n)`.

When the denominator vanishes Lean's convention gives `0`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
noncomputable def flankLikelihood (vtype : T → ℕ) (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) (t : T) (p : W) (n : N) : ℝ :=
  vseq t p n / (vtype t * fref (ref t) p n)

/-- **Composite likelihood of a position.** For a position mutated by a base substitution of
type `t` whose context, read on the strand of its pyrimidine reference base, has nucleotide
`ctx p` at each window offset `p : W`, the product of the substitution-type factor and one
factor per flanking nucleotide,

`λ_pos = λ_t · ∏_{p ∈ W} λ_{t,p,ctx p}`

(`typeLikelihood`, `flankLikelihood`). The source reads `λ_pos > 1` (`λ_pos < 1`) as a position
expected to carry more (fewer) mutations than under a flat mutation distribution. Each
flanking nucleotide contributes a separate multiplicative factor
(`compositeLikelihood_update`) instead of a parameter for every context. The source uses the
offsets `-10, …, -1, 1, …, 10`; for a purine reference base the context is first reverse
complemented.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "Context-dependent
mutability of genomic positions", and Online Methods, "Statistical analyses to identify driver
genes" (second step), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
noncomputable def compositeLikelihood [Fintype T] [Fintype W] (vtype : T → ℕ)
    (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) (t : T) (ctx : W → N) : ℝ :=
  typeLikelihood vtype t * ∏ p, flankLikelihood vtype vseq ref fref t p (ctx p)

/-- **Substitution-type ratios average to one.** For counts `vtype` of mutations of each base
substitution type with at least one mutation in total (`∑_s v_s ≠ 0`), the type likelihood
ratios sum to the number of types: `∑_t λ_t = |T|`, so their mean is `1`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem sum_typeLikelihood [Fintype T] (vtype : T → ℕ) (h : ∑ s, vtype s ≠ 0) :
    ∑ t, typeLikelihood vtype t = Fintype.card T := by
  have hs : (∑ s, (vtype s : ℝ)) ≠ 0 := by exact_mod_cast h
  have hT : (Fintype.card T : ℝ) ≠ 0 := by
    have : Nonempty T := by
      by_contra hT
      rw [not_nonempty_iff] at hT
      exact h (by simp)
    exact_mod_cast Fintype.card_ne_zero
  simp only [typeLikelihood, ← Finset.sum_div]
  field_simp

/-- **Reference-weighted flanking ratios sum to one.** For a substitution type `t` with
`vtype t ≠ 0` mutations, an offset `p` at which every mutation of type `t` has exactly one
flanking nucleotide (`∑_n vseq t p n = vtype t`), and nonzero reference frequencies
`fref (ref t) p n ≠ 0`, the weighted sum of the flanking ratios, with the reference frequencies
as weights, is one: `∑_n fref (ref t) p n · λ_{t,p,n} = 1`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem sum_mul_flankLikelihood [Fintype N] (vtype : T → ℕ) (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) {t : T} {p : W} (ht : vtype t ≠ 0)
    (hf : ∀ n, fref (ref t) p n ≠ 0) (hcount : ∑ n, vseq t p n = vtype t) :
    ∑ n, fref (ref t) p n * flankLikelihood vtype vseq ref fref t p n = 1 := by
  have ht' : (vtype t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hterm : ∀ n, fref (ref t) p n * flankLikelihood vtype vseq ref fref t p n =
      (vseq t p n : ℝ) / vtype t := fun n => by
    rw [flankLikelihood]
    field_simp [hf n]
  simp only [hterm, ← Finset.sum_div]
  rw [div_eq_one_iff_eq ht']
  exact_mod_cast hcount

/-- **A flat context gives a flanking factor of one.** For a substitution type `t` with
`vtype t ≠ 0` mutations, an offset `p` and a nucleotide `n` with `fref (ref t) p n ≠ 0`, if the
observed count matches the reference composition, `vseq t p n = vtype t · fref (ref t) p n`,
then `λ_{t,p,n} = 1`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem flankLikelihood_eq_one (vtype : T → ℕ) (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) {t : T} {p : W} {n : N} (ht : vtype t ≠ 0)
    (hf : fref (ref t) p n ≠ 0) (h : (vseq t p n : ℝ) = vtype t * fref (ref t) p n) :
    flankLikelihood vtype vseq ref fref t p n = 1 := by
  have ht' : (vtype t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [flankLikelihood, h, div_self (mul_ne_zero ht' hf)]

/-- **Each flanking nucleotide contributes a separate factor.** For a substitution type `t`, a
context `ctx`, an offset `p` and a nucleotide `n'`, changing the nucleotide at `p` from `ctx p`
to `n'` multiplies the composite likelihood by the ratio of the two flanking factors at `p` and
leaves the other factors unchanged:

`λ_pos(ctx[p ↦ n']) · λ_{t,p,ctx p} = λ_pos(ctx) · λ_{t,p,n'}`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "Context-dependent
mutability of genomic positions", https://doi.org/10.1038/s41588-019-0572-y (PMC7031046). -/
theorem compositeLikelihood_update [Fintype T] [Fintype W] [DecidableEq W] (vtype : T → ℕ)
    (vseq : T → W → N → ℕ)
    (ref : T → N) (fref : N → W → N → ℝ) (t : T) (ctx : W → N) (p : W) (n' : N) :
    compositeLikelihood vtype vseq ref fref t (Function.update ctx p n') *
        flankLikelihood vtype vseq ref fref t p (ctx p) =
      compositeLikelihood vtype vseq ref fref t ctx *
        flankLikelihood vtype vseq ref fref t p n' := by
  simp only [compositeLikelihood]
  rw [Fintype.prod_eq_mul_prod_compl p, Fintype.prod_eq_mul_prod_compl p (fun q =>
    flankLikelihood vtype vseq ref fref t q (ctx q))]
  have hrest : ∏ q ∈ ({p}ᶜ : Finset W),
      flankLikelihood vtype vseq ref fref t q (Function.update ctx p n' q) =
      ∏ q ∈ ({p}ᶜ : Finset W), flankLikelihood vtype vseq ref fref t q (ctx q) :=
    Finset.prod_congr rfl fun q hq => by
      have hqp : q ≠ p := by simpa using hq
      rw [Function.update_of_ne hqp]
  rw [hrest, Function.update_self]
  ring

/-- **A context-free mutational process gives the type factor alone.** If for a substitution
type `t` with `vtype t ≠ 0` mutations the observed flanking composition matches the reference
composition at every offset and nucleotide, `vseq t p n = vtype t · fref (ref t) p n` with
`fref (ref t) p n ≠ 0`, then every position of type `t` has composite likelihood equal to the
substitution-type factor: `λ_pos(ctx) = λ_t` for every context `ctx`.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem compositeLikelihood_of_flat [Fintype T] [Fintype W] (vtype : T → ℕ)
    (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) {t : T} (ht : vtype t ≠ 0) (hf : ∀ p n, fref (ref t) p n ≠ 0)
    (h : ∀ p n, (vseq t p n : ℝ) = vtype t * fref (ref t) p n) (ctx : W → N) :
    compositeLikelihood vtype vseq ref fref t ctx = typeLikelihood vtype t := by
  rw [compositeLikelihood, Finset.prod_eq_one fun p _ =>
    flankLikelihood_eq_one vtype vseq ref fref ht (hf p (ctx p)) (h p (ctx p)), mul_one]

/-- **The composite likelihood is positive under positive counts.** For a substitution type `t`
with `vtype t ≠ 0` mutations and a context `ctx` whose flanking nucleotides all occur around
mutations of type `t` (`vseq t p (ctx p) ≠ 0`) and in the reference (`0 < fref (ref t) p (ctx p)`),
the composite likelihood is positive, so it can serve as a mutability score.

Source: F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical
analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y
(PMC7031046). -/
theorem compositeLikelihood_pos [Fintype T] [Fintype W] (vtype : T → ℕ)
    (vseq : T → W → N → ℕ) (ref : T → N)
    (fref : N → W → N → ℝ) {t : T} (ht : vtype t ≠ 0) {ctx : W → N}
    (hv : ∀ p, vseq t p (ctx p) ≠ 0) (hf : ∀ p, 0 < fref (ref t) p (ctx p)) :
    0 < compositeLikelihood vtype vseq ref fref t ctx := by
  have ht' : (0 : ℝ) < vtype t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hsum : (0 : ℝ) < ∑ s, (vtype s : ℝ) :=
    lt_of_lt_of_le ht' (Finset.single_le_sum (fun s _ => Nat.cast_nonneg (vtype s))
      (Finset.mem_univ t))
  have hT : (0 : ℝ) < Fintype.card T := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨t⟩
  refine mul_pos (div_pos ht' (div_pos hsum hT)) (Finset.prod_pos fun p _ => ?_)
  have hvp : (0 : ℝ) < vseq t p (ctx p) := by exact_mod_cast Nat.pos_of_ne_zero (hv p)
  exact div_pos hvp (mul_pos ht' (hf p))

end CompositeLikelihood

end Domains.Biology.CancerGenomics.NucleotideContext
