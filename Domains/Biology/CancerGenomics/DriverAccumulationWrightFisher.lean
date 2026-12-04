/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Data.ENat.Lattice

/-!
# Driver-accumulation Wright–Fisher model

Beerenwinkel, Antal, Dingli, Traulsen, Kinzler, Velculescu, Vogelstein and Nowak model the
somatic evolution of a growing colonic adenoma by a Wright–Fisher process. Fix integers
`d ≥ k ≥ 1` (susceptible driver genes and the number of driver mutations that defines cancer), a
per-gene mutation probability per cell division `u` with `0 < u < 1` and a selective advantage
`s ≥ 0` per driver mutation (`Params`). Cells are tracked by their error class `j ∈ {0, …, k}`:
class `j < k` holds the cells with exactly `j` mutated drivers and class `k` the cells with at
least `k`. A generation is the vector of class counts `(N_0(t), …, N_k(t))`, with frequencies
`x_j = N_j / N` (`freq`).

* Class `j` has relative fitness `w_j = (1 + s)^j / ∑_ℓ (1 + s)^ℓ x_ℓ` (`relFitness`, with
  denominator `meanAbsoluteFitness`).
* A child of a class-`i` parent lands in class `j < k` with probability
  `C(d - i, j - i) u^(j - i) (1 - u)^(d - j)` if `i ≤ j` and `0` if `i > j` (no back
  mutation), and in class `k` with probability `Pr[Bin(d - i, u) ≥ k - i]` (`childClassProb`,
  `reachTopProb`).
* A cell of generation `t + 1` lies in class `j` with probability
  `θ_j = ∑_i w_i x_i(t) · childClassProb i j` (`classProb`).
* Given generation `t`, generation `t + 1` is `Multinomial(N(t + 1); θ_0, …, θ_k)`
  (`nextGenLaw`), where `N : ℕ → ℕ` is a given sequence of population sizes. `pathLaw` is the law
  of the whole sequence of generations started from a given generation `0`, built from these
  transition kernels (`driverKernel`) by Mathlib's Ionescu-Tulcea trajectory measure.
* The waiting time to cancer `t_k` is the first generation with `N_k(t) > 0` (`waitingTime`,
  `⊤` if there is none).

## Main results

* `childClassProb_eq_binomial`: `childClassProb i j` is the mass that `Bin(d - i, u)` puts on the
  numbers `r` of new mutations with `min (i + r) k = j`.
* `sum_childClassProb`: for every parent class `i`, `∑_j childClassProb i j = 1`.
* `reachTopProb_eq_sum`: `Pr[Bin(d - i, u) ≥ k - i]` is the finite sum of the binomial masses
  `C(d - i, r) u^r (1 - u)^(d - i - r)` over `k - i ≤ r ≤ d - i`; `reachTopProb_last`: it is
  `1` for `i = k`.
* `classProb_of_lt`: for `j < k`,
  `θ_j = ∑_{i ≤ j} C(d - i, j - i) u^(j - i) (1 - u)^(d - j) w_i x_i`; `classProb_last`:
  `θ_k = ∑_i w_i x_i Pr[Bin(d - i, u) ≥ k - i]`.
* `sum_relFitness_mul`: `∑_i w_i x_i = 1` whenever `∑_ℓ (1 + s)^ℓ x_ℓ ≠ 0`;
  `one_le_meanAbsoluteFitness`: `∑_ℓ (1 + s)^ℓ x_ℓ ≥ 1` when `x_j ≥ 0` for all `j` and
  `∑_j x_j = 1`.
* `classProb_nonneg`: `θ_j ≥ 0` when `x_j ≥ 0` for all `j`; `sum_classProb`: `∑_j θ_j = 1`
  whenever `∑_ℓ (1 + s)^ℓ x_ℓ ≠ 0`; `sum_classProb_freq`: `∑_j θ_j = 1` at the frequencies of a
  generation with at least one cell.
* `nextGenLaw_apply`: for a generation `m` with at least one cell, the next generation is `m'`
  with probability `N(t + 1)! / ∏_j m'_j! · ∏_j θ_j^(m'_j)` if `∑_j m'_j = N(t + 1)`, and `0`
  otherwise.
* `ae_eval_zero_pathLaw`, `map_eval_one_pathLaw`: under `pathLaw` the generation-`0` state is the
  given one almost surely, and generation `1` has the law `nextGenLaw` of it with `N(1)` cells;
  `pathLaw_real_eval_one` gives its masses when generation `0` has at least one cell.
* `waitingTime_eq_coe_iff`: `t_k = t` iff `N_k(t) > 0` and `N_k(t') = 0` for all `t' < t`;
  `waitingTime_eq_top_iff`: `t_k = ⊤` iff `N_k(t) = 0` for all `t`.
* `ae_waitingTime_eq_zero`: if generation `0` has a top-class cell, then `t_k = 0` almost surely;
  `pathLaw_real_waitingTime_eq_one`: if generation `0` has at least one cell and none in the top
  class, then `t_k = 1` with probability `1 - (1 - θ_k)^(N(1))`.

## References

* N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
  B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*,
  PLoS Comput. Biol. 3(11) (2007), e225, Results (p. 2240) and Methods, “Wright-Fisher process”
  (pp. 2244–2245). <https://doi.org/10.1371/journal.pcbi.0030225>, PMCID PMC2065895.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), §VI.2 (binomial distribution) and §VI.9 (multinomial distribution).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal unitInterval

namespace Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher

noncomputable section

/-- **Parameters of the driver-accumulation Wright–Fisher model.** `d` is the number of
susceptible driver genes, `k` the number of driver mutations that defines cancer, `u` the
per-gene mutation probability per cell division and `s` the selective advantage per driver
mutation, with `d ≥ k ≥ 1`, `0 < u < 1` and `s ≥ 0`. Error classes are indexed by
`Fin (k + 1)`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240, and Methods, “Wright-Fisher process”, p. 2244. -/
structure Params where
  /-- The number `d` of susceptible driver genes. -/
  d : ℕ
  /-- The number `k` of driver mutations that defines cancer. -/
  k : ℕ
  /-- The per-gene mutation probability `u` per cell division. -/
  u : ℝ
  /-- The selective advantage `s` per driver mutation. -/
  s : ℝ
  /-- `k ≥ 1`. -/
  one_le_k : 1 ≤ k
  /-- `k ≤ d`. -/
  k_le_d : k ≤ d
  /-- `u > 0`. -/
  u_pos : 0 < u
  /-- `u < 1`. -/
  u_lt_one : u < 1
  /-- `s ≥ 0`. -/
  s_nonneg : 0 ≤ s

variable (P : Params)

/-- **Mean absolute fitness of the error classes.** For class frequencies `x`, the sum
`∑_{ℓ = 0}^{k} (1 + s)^ℓ x_ℓ`, the denominator of the relative fitness.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (denominator of `w_j`). -/
def meanAbsoluteFitness (x : Fin (P.k + 1) → ℝ) : ℝ :=
  ∑ l : Fin (P.k + 1), (1 + P.s) ^ (l : ℕ) * x l

/-- **Relative fitness of an error class.** For class frequencies `x`,
`w_j = (1 + s)^j / ∑_{ℓ = 0}^{k} (1 + s)^ℓ x_ℓ`; when the denominator is `0` this is Lean's junk
value `0`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
def relFitness (x : Fin (P.k + 1) → ℝ) (j : Fin (P.k + 1)) : ℝ :=
  (1 + P.s) ^ (j : ℕ) / meanAbsoluteFitness P x

/-- **Probability that a child reaches the top class.** For a parent with `i` mutated drivers,
`Pr[Bin(d - i, u) ≥ k - i]`: the mass that Mathlib's binomial law `Bin(d - i, u)` of the number
of new mutations among the `d - i` unmutated drivers puts on `{r | k - i ≤ r}` (natural
subtraction).

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240 (cancer once any `k` of the `d` genes are mutated),
and Methods, “Wright-Fisher process”, p. 2244 (per-gene mutation probability `u`, no back
mutation). -/
def reachTopProb (i : Fin (P.k + 1)) : ℝ :=
  (binomial (P.d - i) ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩).real {r | P.k - (i : ℕ) ≤ r}

/-- **Class of a child of a class-`i` parent.** The probability that a child of a parent in
class `i` lies in class `j`: for `j < k` it is `C(d - i, j - i) u^(j - i) (1 - u)^(d - j)` if
`i ≤ j` and `0` if `i > j`; for `j = k` it is `reachTopProb i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (summand of `θ_j`). -/
def childClassProb (i j : Fin (P.k + 1)) : ℝ :=
  if (j : ℕ) < P.k then
    if i ≤ j then
      ((P.d - i).choose ((j : ℕ) - i) : ℝ) * P.u ^ ((j : ℕ) - i) * (1 - P.u) ^ (P.d - j)
    else 0
  else reachTopProb P i

/-- **Class probabilities of the next generation.** For class frequencies `x`,
`θ_j = ∑_{i = 0}^{k} w_i x_i · childClassProb i j`: a parent of class `i` is chosen with
probability `w_i x_i` and its child lands in class `j` with probability `childClassProb i j`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (display for `θ_j`). -/
def classProb (x : Fin (P.k + 1) → ℝ) (j : Fin (P.k + 1)) : ℝ :=
  ∑ i, relFitness P x i * x i * childClassProb P i j

/-- **Class frequencies of a generation.** For class counts `m`, `x_j = m_j / ∑_i m_i`; for the
empty generation (all counts `0`) every frequency is Lean's junk value `0`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (`x_i = N_i / N`). -/
def freq {ι : Type*} [Fintype ι] (m : ι → ℕ) (j : ι) : ℝ :=
  m j / ∑ i, (m i : ℝ)

/-- **The relative fitnesses are normalized.** If `∑_ℓ (1 + s)^ℓ x_ℓ ≠ 0`, then
`∑_{i = 0}^{k} w_i x_i = 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (`⟨w⟩ = ∑_j x_j w_j`). -/
theorem sum_relFitness_mul {x : Fin (P.k + 1) → ℝ} (h : meanAbsoluteFitness P x ≠ 0) :
    ∑ i, relFitness P x i * x i = 1 := by
  simp only [relFitness, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_self h

/-- **The mean absolute fitness of a probability vector is at least one.** If `x_j ≥ 0` for
every class `j` and `∑_j x_j = 1`, then `∑_ℓ (1 + s)^ℓ x_ℓ ≥ 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (denominator of `w_j`). -/
theorem one_le_meanAbsoluteFitness {x : Fin (P.k + 1) → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hx1 : ∑ j, x j = 1) : 1 ≤ meanAbsoluteFitness P x := by
  rw [← hx1, meanAbsoluteFitness]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : 1 ≤ (1 + P.s) ^ (l : ℕ) := one_le_pow₀ (by linarith [P.s_nonneg])
  exact le_mul_of_one_le_left (hx l) h1

/-- **Relative fitnesses are nonnegative.** If `x_j ≥ 0` for every class `j`, then `w_i ≥ 0`
for every class `i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem relFitness_nonneg {x : Fin (P.k + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin (P.k + 1)) :
    0 ≤ relFitness P x i :=
  div_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) (by
    unfold meanAbsoluteFitness
    exact Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) (hx l))

/-- **Top-class probability as a finite binomial sum.** For every class `i`,
`Pr[Bin(d - i, u) ≥ k - i] = ∑_{r = k - i}^{d - i} C(d - i, r) u^r (1 - u)^(d - i - r)`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.2; N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler,
V. E. Velculescu, B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to
cancer*, PLoS Comput. Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem reachTopProb_eq_sum (i : Fin (P.k + 1)) :
    reachTopProb P i = ∑ r ∈ Finset.Icc (P.k - (i : ℕ)) (P.d - i),
      ((P.d - i).choose r : ℝ) * P.u ^ r * (1 - P.u) ^ (P.d - i - r) := by
  have hle : ∀ᵐ r ∂binomial (P.d - i) ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩, r ≤ P.d - i :=
    ae_le_of_hasLaw_binomial (X := id) ⟨aemeasurable_id, Measure.map_id⟩
  have hset : {r : ℕ | P.k - (i : ℕ) ≤ r}
      =ᵐ[binomial (P.d - i) ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩]
      ((Finset.Icc (P.k - (i : ℕ)) (P.d - i) : Finset ℕ) : Set ℕ) := by
    filter_upwards [hle] with r hr
    simp [hr]
  rw [reachTopProb, measureReal_congr hset, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [binomial_real_singleton]

/-- **A top-class parent has only top-class children.** `Pr[Bin(d - k, u) ≥ 0] = 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (no back mutation). -/
theorem reachTopProb_last : reachTopProb P (Fin.last P.k) = 1 := by
  rw [reachTopProb, Fin.val_last, Nat.sub_self]
  simp

/-- **Child classes from the binomial number of new mutations.** For classes `i` and `j`,
`childClassProb i j` is the mass that the binomial law `Bin(d - i, u)` of the number `r` of new
mutations puts on `{r | min (i + r) k = j}`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244; W. Feller, *An Introduction
to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), §VI.2. -/
theorem childClassProb_eq_binomial (i j : Fin (P.k + 1)) :
    childClassProb P i j = (binomial (P.d - i) ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩).real
      {r | min ((i : ℕ) + r) P.k = j} := by
  have hj := j.is_lt
  have hi := i.is_lt
  have hkd := P.k_le_d
  unfold childClassProb
  split_ifs with hjk hij
  · have hij' : (i : ℕ) ≤ j := hij
    have hset : {r : ℕ | min ((i : ℕ) + r) P.k = j} = {(j : ℕ) - i} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      omega
    rw [hset, binomial_real_singleton]
    have he : P.d - (i : ℕ) - ((j : ℕ) - i) = P.d - j := by omega
    rw [he]
  · have hij' : ¬ (i : ℕ) ≤ j := hij
    have hset : {r : ℕ | min ((i : ℕ) + r) P.k = j} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hset, measureReal_empty]
  · unfold reachTopProb
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    omega

/-- **Child-class probabilities are nonnegative.** `childClassProb i j ≥ 0` for all classes.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem childClassProb_nonneg (i j : Fin (P.k + 1)) : 0 ≤ childClassProb P i j := by
  rw [childClassProb_eq_binomial]
  exact measureReal_nonneg

/-- **Child classes partition the outcomes.** For every parent class `i`,
`∑_{j = 0}^{k} childClassProb i j = 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem sum_childClassProb (i : Fin (P.k + 1)) : ∑ j, childClassProb P i j = 1 := by
  simp_rw [childClassProb_eq_binomial]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (P.k + 1))))
      fun j : Fin (P.k + 1) => {r : ℕ | min ((i : ℕ) + r) P.k = j} := by
    intro j _ j' _ hjj'
    refine Set.disjoint_left.2 fun r h1 h2 => hjj' (Fin.ext ?_)
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  have hU : (⋃ j ∈ (Finset.univ : Finset (Fin (P.k + 1))),
      {r : ℕ | min ((i : ℕ) + r) P.k = j}) = Set.univ := by
    ext r
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact ⟨⟨min ((i : ℕ) + r) P.k, by omega⟩, rfl⟩
  rw [← measureReal_biUnion_finset hd fun j _ => MeasurableSet.of_discrete, hU]
  simp

/-- **Class probabilities are nonnegative.** If `x_j ≥ 0` for every class `j`, then `θ_j ≥ 0`
for every class `j`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem classProb_nonneg {x : Fin (P.k + 1) → ℝ} (hx : ∀ j, 0 ≤ x j) (j : Fin (P.k + 1)) :
    0 ≤ classProb P x j :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (relFitness_nonneg P hx i) (hx i)) (childClassProb_nonneg P i j)

/-- **Class probabilities sum to one.** If `∑_ℓ (1 + s)^ℓ x_ℓ ≠ 0`, then
`∑_{j = 0}^{k} θ_j = 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
theorem sum_classProb {x : Fin (P.k + 1) → ℝ} (h : meanAbsoluteFitness P x ≠ 0) :
    ∑ j, classProb P x j = 1 := by
  simp only [classProb]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_childClassProb, mul_one]
  exact sum_relFitness_mul P h

/-- **Class probabilities of the lower classes.** For a class `j` with `j < k`,
`θ_j = ∑_{i ≤ j} C(d - i, j - i) u^(j - i) (1 - u)^(d - j) w_i x_i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244 (display for `θ_j`). -/
theorem classProb_of_lt (x : Fin (P.k + 1) → ℝ) {j : Fin (P.k + 1)} (hj : (j : ℕ) < P.k) :
    classProb P x j = ∑ i ∈ Finset.Iic j, ((P.d - i).choose ((j : ℕ) - i) : ℝ) *
      P.u ^ ((j : ℕ) - i) * (1 - P.u) ^ (P.d - j) * relFitness P x i * x i := by
  have h : ∀ i, relFitness P x i * x i * childClassProb P i j =
      if i ∈ Finset.Iic j then ((P.d - i).choose ((j : ℕ) - i) : ℝ) *
        P.u ^ ((j : ℕ) - i) * (1 - P.u) ^ (P.d - j) * relFitness P x i * x i else 0 := by
    intro i
    by_cases hij : i ≤ j
    · simp only [childClassProb, Finset.mem_Iic, hj, hij, ↓reduceIte]
      ring
    · simp only [childClassProb, Finset.mem_Iic, hj, hij, ↓reduceIte, mul_zero]
  rw [classProb, Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Class probability of the top class.** `θ_k = ∑_{i = 0}^{k} w_i x_i Pr[Bin(d - i, u) ≥ k - i]`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240, and Methods, “Wright-Fisher process”, p. 2244. -/
theorem classProb_last (x : Fin (P.k + 1) → ℝ) :
    classProb P x (Fin.last P.k) = ∑ i, relFitness P x i * x i * reachTopProb P i := by
  simp only [classProb, childClassProb, Fin.val_last, lt_self_iff_false, ↓reduceIte]

/-- **Frequencies are nonnegative.** `x_j = m_j / ∑_i m_i ≥ 0` for all counts `m`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem freq_nonneg {ι : Type*} [Fintype ι] (m : ι → ℕ) (j : ι) : 0 ≤ freq m j :=
  div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- **Frequencies of a nonempty generation sum to one.** If `∑_i m_i ≠ 0`, then
`∑_j m_j / ∑_i m_i = 1`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem sum_freq {ι : Type*} [Fintype ι] {m : ι → ℕ} (h : ∑ i, m i ≠ 0) :
    ∑ j, freq m j = 1 := by
  have h' : (∑ i, (m i : ℝ)) ≠ 0 := by exact_mod_cast h
  simp only [freq, ← Finset.sum_div]
  exact div_self h'

/-- **Class probabilities of a nonempty generation sum to one.** If the class counts `m`
satisfy `∑_i m_i ≠ 0`, then `∑_j θ_j = 1` at the frequencies `x_j = m_j / ∑_i m_i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
theorem sum_classProb_freq {m : Fin (P.k + 1) → ℕ} (h : ∑ i, m i ≠ 0) :
    ∑ j, classProb P (freq m) j = 1 :=
  sum_classProb P (lt_of_lt_of_le one_pos
    (one_le_meanAbsoluteFitness P (freq_nonneg m) (sum_freq h))).ne'

/-- **Law of the next generation.** From a generation with class counts `m` and `∑_i m_i ≠ 0`,
the next generation of `M` cells is `Multinomial(M; θ_0, …, θ_k)` with `θ_j = classProb x j`
at the frequencies `x_j = m_j / ∑_i m_i`, as a `PMF` on count vectors. By convention the empty
generation (`∑_i m_i = 0`) is followed by the empty generation.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245 (multinomial
update). -/
def nextGenLaw (M : ℕ) (m : Fin (P.k + 1) → ℕ) : PMF (Fin (P.k + 1) → ℕ) :=
  if h : ∑ i, m i = 0 then PMF.pure 0
  else multinomial M (classProb P (freq m)) (classProb_nonneg P (freq_nonneg m))
    (sum_classProb_freq P h)

/-- **Masses of the next generation.** If `∑_i m_i ≠ 0`, the next generation of `M` cells is
`m'` with probability `multinomialReal M θ m'`, which is `M! / ∏_j m'_j! · ∏_j θ_j^(m'_j)` when
`∑_j m'_j = M` and `0` otherwise, where `θ_j = classProb x j` at `x_j = m_j / ∑_i m_i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2245 (multinomial display). -/
theorem nextGenLaw_apply (M : ℕ) {m : Fin (P.k + 1) → ℕ} (h : ∑ i, m i ≠ 0)
    (m' : Fin (P.k + 1) → ℕ) :
    nextGenLaw P M m m' = ENNReal.ofReal (multinomialReal M (classProb P (freq m)) m') := by
  simp only [nextGenLaw, h, ↓reduceDIte, multinomial_apply]

/-- **The empty generation stays empty.** If `∑_i m_i = 0`, the next generation is `0` almost
surely.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem nextGenLaw_of_sum_eq_zero (M : ℕ) {m : Fin (P.k + 1) → ℕ} (h : ∑ i, m i = 0) :
    nextGenLaw P M m = PMF.pure 0 := by
  unfold nextGenLaw
  split_ifs
  rfl

/-- **Transition kernel of generation `n`.** Given the generations `0, …, n` (an element of
`Π _ : Iic n, Fin (k + 1) → ℕ`), generation `n + 1` has law `nextGenLaw (N (n + 1))` of
generation `n`, where `N : ℕ → ℕ` is the sequence of population sizes.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
def driverKernel (N : ℕ → ℕ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Fin (P.k + 1) → ℕ) (Fin (P.k + 1) → ℕ) :=
  Kernel.ofFunOfCountable fun h =>
    (nextGenLaw P (N (n + 1)) (h ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure

/-- **The transition kernels are Markov kernels.** Each `driverKernel N n` maps every history to
a probability measure.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2245. -/
instance isMarkovKernel_driverKernel (N : ℕ → ℕ) (n : ℕ) :
    IsMarkovKernel (driverKernel P N n) :=
  ⟨fun h => by
    change IsProbabilityMeasure (nextGenLaw P (N (n + 1)) (h ⟨n, _⟩)).toMeasure
    infer_instance⟩

/-- **Law of the sequence of generations.** For population sizes `N : ℕ → ℕ` and a
generation-`0` state `m₀`, the measure on sequences `ω : ℕ → Fin (k + 1) → ℕ` of generations
given by Mathlib's Ionescu-Tulcea trajectory measure `Kernel.traj` of the kernels
`driverKernel N`, started at time `0` from `m₀`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
def pathLaw (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) : Measure (ℕ → Fin (P.k + 1) → ℕ) :=
  Kernel.traj (X := fun _ => Fin (P.k + 1) → ℕ) (driverKernel P N) 0 (fun _ => m₀)

/-- **The law of the generations is a probability measure.**

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
instance isProbabilityMeasure_pathLaw (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) :
    IsProbabilityMeasure (pathLaw P N m₀) := by
  unfold pathLaw
  infer_instance

/-- **The waiting time to cancer.** For a sequence `ω` of generations,
`t_k = inf {t | N_k(t) > 0}` in `ℕ∞`, the first generation with a cell in the top class; it is
`⊤` when no generation has one.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240 (first appearance of any `k`-fold mutant). -/
def waitingTime (ω : ℕ → Fin (P.k + 1) → ℕ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : 0 < ω t (Fin.last P.k)), (t : ℕ∞)

/-- **The generation-`0` state.** Under `pathLaw N m₀`, generation `0` is `m₀` almost surely.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2244. -/
theorem ae_eval_zero_pathLaw (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) :
    ∀ᵐ ω ∂pathLaw P N m₀, ω 0 = m₀ := by
  have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => Fin (P.k + 1) → ℕ)
    (κ := driverKernel P N) 0 0 (fun _ => m₀)
  rw [Kernel.partialTraj_self, Kernel.id_apply] at h
  have h' : ∀ᵐ x ∂(Measure.dirac (fun _ : Finset.Iic 0 => m₀)),
      x ⟨0, Finset.mem_Iic.2 le_rfl⟩ = m₀ :=
    (ae_dirac_iff MeasurableSet.of_discrete).2 rfl
  rw [← h] at h'
  exact ae_of_ae_map (measurable_frestrictLe 0).aemeasurable h'

/-- **Law of generation `1`.** Under `pathLaw N m₀`, generation `1` has law
`nextGenLaw (N 1) m₀`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, pp. 2244–2245. -/
theorem map_eval_one_pathLaw (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) :
    (pathLaw P N m₀).map (fun ω => ω 1) = (nextGenLaw P (N 1) m₀).toMeasure := by
  have h := congrArg (fun κ' => κ' (fun _ => m₀))
    (Kernel.map_traj_succ_self (X := fun _ => Fin (P.k + 1) → ℕ) (κ := driverKernel P N)
      (a := 0))
  simp only [Kernel.map_apply _ (measurable_pi_apply _)] at h
  exact h

/-- **Masses of generation `1`.** If the generation-`0` state `m₀` has `∑_i m₀_i ≠ 0`, then
under `pathLaw N m₀` generation `1` equals `m` with probability `multinomialReal (N 1) θ m`,
where `θ_j = classProb x j` at `x_j = m₀_j / ∑_i m₀_i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Methods, “Wright-Fisher process”, p. 2245 (multinomial display). -/
theorem pathLaw_real_eval_one (N : ℕ → ℕ) {m₀ : Fin (P.k + 1) → ℕ} (h : ∑ i, m₀ i ≠ 0)
    (m : Fin (P.k + 1) → ℕ) :
    (pathLaw P N m₀).real {ω | ω 1 = m} = multinomialReal (N 1) (classProb P (freq m₀)) m := by
  have hm := map_measureReal_apply (μ := pathLaw P N m₀) (measurable_pi_apply 1)
    (measurableSet_singleton m)
  rw [map_eval_one_pathLaw] at hm
  change (pathLaw P N m₀).real ((fun ω : ℕ → Fin (P.k + 1) → ℕ => ω 1) ⁻¹' {m}) = _
  rw [← hm, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m),
    nextGenLaw_apply P _ h,
    ENNReal.toReal_ofReal (multinomialReal_nonneg (classProb_nonneg P (freq_nonneg m₀)) m)]

/-- **Characterization of the waiting time.** For a sequence `ω` of generations and `t : ℕ`,
`t_k = t` if and only if `N_k(t) > 0` and `N_k(t') = 0` for every `t' < t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240. -/
theorem waitingTime_eq_coe_iff (ω : ℕ → Fin (P.k + 1) → ℕ) (t : ℕ) :
    waitingTime P ω = t ↔ 0 < ω t (Fin.last P.k) ∧ ∀ t' < t, ω t' (Fin.last P.k) = 0 := by
  have hle : ∀ s, 0 < ω s (Fin.last P.k) → waitingTime P ω ≤ s := fun s hs =>
    iInf₂_le (f := fun (s : ℕ) (_ : 0 < ω s (Fin.last P.k)) => (s : ℕ∞)) s hs
  have hge : ∀ t : ℕ, (∀ s, 0 < ω s (Fin.last P.k) → t ≤ s) → (t : ℕ∞) ≤ waitingTime P ω :=
    fun t h => le_iInf₂ fun s hs => by exact_mod_cast h s hs
  constructor
  · intro h
    refine ⟨?_, fun s hs => ?_⟩
    · by_contra h0
      have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ waitingTime P ω := by
        refine hge (t + 1) fun s hs => ?_
        have hts : (t : ℕ∞) ≤ s := by rw [← h]; exact hle s hs
        have hts' : t ≤ s := by exact_mod_cast hts
        rcases hts'.lt_or_eq with hlt | heq
        · omega
        · subst heq
          exact absurd hs h0
      rw [h] at h1
      norm_cast at h1
      omega
    · by_contra h0
      have h1 := hle s (Nat.pos_of_ne_zero h0)
      rw [h] at h1
      norm_cast at h1
      omega
  · rintro ⟨h1, h2⟩
    refine le_antisymm (hle t h1) (hge t fun s hs => ?_)
    by_contra hst
    exact (Nat.pos_iff_ne_zero.1 hs) (h2 s (by omega))

/-- **No cancer ever.** For a sequence `ω` of generations, `t_k = ⊤` if and only if
`N_k(t) = 0` for every generation `t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240. -/
theorem waitingTime_eq_top_iff (ω : ℕ → Fin (P.k + 1) → ℕ) :
    waitingTime P ω = ⊤ ↔ ∀ t, ω t (Fin.last P.k) = 0 := by
  simp [waitingTime, iInf_eq_top]

-- The multinomial mass of the count vectors with no ball in the last cell.
private lemma sum_multinomialReal_last_eq_zero {n M : ℕ} {θ : Fin (n + 1) → ℝ}
    (hθ : ∑ j, θ j = 1) :
    ∑ m ∈ (piAntidiag univ M).filter (fun m => m (Fin.last n) = 0), multinomialReal M θ m =
      (1 - θ (Fin.last n)) ^ M := by
  classical
  have hsum : ∑ j, Function.update θ (Fin.last n) 0 j = 1 - θ (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hθ ⊢
    simp only [Function.update_self, add_zero]
    rw [Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _]
    linarith
  rw [Finset.sum_filter, ← hsum, ← sum_multinomialReal_eq_pow M]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · simp only [multinomialReal]
    split_ifs with hs
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = Fin.last n
      · subst hi
        simp [hm]
      · rw [Function.update_of_ne hi]
    · rfl
  · symm
    simp only [multinomialReal]
    split_ifs with hs
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ (Fin.last n)) ?_)
      simp [zero_pow hm]
    · rfl

-- The probability that a nonempty generation produces no top-class cell among `M` cells.
private lemma nextGenLaw_real_last_eq_zero (M : ℕ) {m₀ : Fin (P.k + 1) → ℕ}
    (h : ∑ i, m₀ i ≠ 0) :
    (nextGenLaw P M m₀).toMeasure.real {m | m (Fin.last P.k) = 0} =
      (1 - classProb P (freq m₀) (Fin.last P.k)) ^ M := by
  classical
  set S : Finset (Fin (P.k + 1) → ℕ) :=
    (piAntidiag univ M).filter (fun m => m (Fin.last P.k) = 0) with hS
  have hnull : (nextGenLaw P M m₀).toMeasure {m | ∑ i, m i ≠ M} = 0 := by
    rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    refine Set.disjoint_left.2 fun m hm hm' => ?_
    rw [PMF.mem_support_iff, nextGenLaw_apply P M h, multinomialReal_of_sum_ne hm',
      ENNReal.ofReal_zero] at hm
    exact hm rfl
  have hae : {m : Fin (P.k + 1) → ℕ | m (Fin.last P.k) = 0}
      =ᵐ[(nextGenLaw P M m₀).toMeasure] (S : Set (Fin (P.k + 1) → ℕ)) := by
    have h1 : ∀ᵐ m ∂(nextGenLaw P M m₀).toMeasure, ∑ i, m i = M := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [h1] with m hm
    simp [hS, mem_piAntidiag, hm]
  rw [measureReal_congr hae, measureReal_def, PMF.toMeasure_apply_finset]
  rw [Finset.sum_congr rfl fun m _ => nextGenLaw_apply P M h m,
    ← ENNReal.ofReal_sum_of_nonneg fun m _ =>
      multinomialReal_nonneg (classProb_nonneg P (freq_nonneg m₀)) m,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ =>
      multinomialReal_nonneg (classProb_nonneg P (freq_nonneg m₀)) m),
    hS, sum_multinomialReal_last_eq_zero (sum_classProb_freq P h)]

/-- **Cancer present from the start.** If the generation-`0` state `m₀` has a top-class cell
(`m₀_k > 0`), then under `pathLaw N m₀` the waiting time is `t_k = 0` almost surely.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240. -/
theorem ae_waitingTime_eq_zero (N : ℕ → ℕ) {m₀ : Fin (P.k + 1) → ℕ}
    (h0 : 0 < m₀ (Fin.last P.k)) : ∀ᵐ ω ∂pathLaw P N m₀, waitingTime P ω = 0 := by
  filter_upwards [ae_eval_zero_pathLaw P N m₀] with ω hω
  have := (waitingTime_eq_coe_iff P ω 0).2
    ⟨by rw [hω]; exact h0, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  simpa using this

/-- **Cancer in the first generation.** If the generation-`0` state `m₀` has `∑_i m₀_i ≠ 0` and
no top-class cell (`m₀_k = 0`), then under `pathLaw N m₀` the waiting time is `t_k = 1` with
probability `1 - (1 - θ_k)^(N 1)`, where `θ_k = classProb x k` at `x_j = m₀_j / ∑_i m₀_i`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, *Genetic progression and the waiting time to cancer*, PLoS Comput.
Biol. 3(11) (2007), e225, Results, p. 2240, and Methods, “Wright-Fisher process”,
pp. 2244–2245. -/
theorem pathLaw_real_waitingTime_eq_one (N : ℕ → ℕ) {m₀ : Fin (P.k + 1) → ℕ}
    (h : ∑ i, m₀ i ≠ 0) (h0 : m₀ (Fin.last P.k) = 0) :
    (pathLaw P N m₀).real {ω | waitingTime P ω = 1} =
      1 - (1 - classProb P (freq m₀) (Fin.last P.k)) ^ N 1 := by
  have hmeas : MeasurableSet ((fun ω : ℕ → Fin (P.k + 1) → ℕ => ω 1) ⁻¹'
      {m : Fin (P.k + 1) → ℕ | m (Fin.last P.k) = 0}) :=
    measurable_pi_apply 1 MeasurableSet.of_discrete
  have hae : {ω | waitingTime P ω = 1} =ᵐ[pathLaw P N m₀]
      ((fun ω : ℕ → Fin (P.k + 1) → ℕ => ω 1) ⁻¹'
        {m : Fin (P.k + 1) → ℕ | m (Fin.last P.k) = 0})ᶜ := by
    filter_upwards [ae_eval_zero_pathLaw P N m₀] with ω hω
    have := waitingTime_eq_coe_iff P ω 1
    rw [Nat.cast_one] at this
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, this, Nat.lt_one_iff,
      forall_eq, hω, h0, and_true, Nat.pos_iff_ne_zero]
  have hm := map_measureReal_apply (μ := pathLaw P N m₀) (measurable_pi_apply 1)
    (MeasurableSet.of_discrete (s := {m : Fin (P.k + 1) → ℕ | m (Fin.last P.k) = 0}))
  rw [map_eval_one_pathLaw, nextGenLaw_real_last_eq_zero P _ h] at hm
  rw [measureReal_congr hae, measureReal_compl hmeas, probReal_univ, ← hm]

end

end Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
