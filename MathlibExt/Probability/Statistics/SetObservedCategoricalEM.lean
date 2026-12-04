/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# MAP EM for categorical data observed as sets

Each of `N` observations has a latent category `zᵢ` in a finite set `ι`, drawn independently from
a categorical law with probabilities `π`, and reveals only a finite set `Sᵢ ⊆ ι` of categories
that contains `zᵢ`. With a Dirichlet prior whose parameters are `cⱼ + 1` (so `cⱼ` acts as
pseudo-counts), the posterior-mode EM algorithm alternates

* the E-step `rᵢⱼ = πⱼ 𝟙[j ∈ Sᵢ] / ∑_{j' ∈ Sᵢ} πⱼ'` (`responsibility`), and
* the M-step `π'ⱼ = (∑ᵢ rᵢⱼ + cⱼ) / (N + ∑ⱼ' cⱼ')` (`mapStep`).

This is the algorithm of mHi-C (Zheng, Ay and Keleş 2019) for multi-mapping Hi-C read pairs, where
the categories are bin pairs, `Sᵢ` is the set of bin pairs to which read pair `i` aligns, and
`cⱼ = N · Spline(j)` (`Domains.Biology.Omics.HiCMultiReadAllocation`).

## Main definitions

* `responsibility S π i j`, `expectedCount S π j`, `mapStep S c π j`: the E-step weights, their
  sums over observations, and the M-step.
* `completeLikelihood S π z`: `∏ᵢ 𝟙[zᵢ ∈ Sᵢ] π_{zᵢ}`, the probability of the latent categories
  `z` together with the observed sets.
* `posteriorKernel S c π`: `(∏ᵢ ∑_{j ∈ Sᵢ} πⱼ) · ∏ⱼ πⱼ ^ cⱼ`, the observed-data likelihood times
  the Dirichlet kernel.
* `categorical π`: the categorical law `∑ⱼ πⱼ δⱼ` on `ι`.

## Main results

* `sum_completeLikelihood`: summing the complete-data likelihood over all latent categories gives
  the observed-data likelihood `∏ᵢ ∑_{j ∈ Sᵢ} πⱼ`; `completeLikelihood_eq_prod_pow` writes it as
  `∏ⱼ πⱼ ^ #{i | zᵢ = j}` when every `zᵢ ∈ Sᵢ`.
* `pi_categorical_alignable` and `cond_pi_categorical_eval`: for independent categorical draws,
  the event `∀ i, zᵢ ∈ Sᵢ` has probability `∏ᵢ ∑_{j ∈ Sᵢ} πⱼ`, and conditionally on it the
  probability that `zᵢ = j` is the E-step weight `rᵢⱼ`.
* `sum_responsibility`, `sum_expectedCount`, `sum_mapStep`, `mapStep_nonneg`: the E-step weights
  of an observation sum to `1`, the expected counts to `N`, and the M-step is a probability vector.
* `prod_rpow_le_prod_mapStep_rpow`: the M-step maximizes `∏ⱼ qⱼ ^ (∑ᵢ rᵢⱼ + cⱼ)` over probability
  vectors `q`.
* `posteriorKernel_le_posteriorKernel_mapStep` (**EM ascent**): one EM step does not decrease the
  observed-data posterior kernel, and `monotone_posteriorKernel_iterate`: it is nondecreasing along
  the EM iterates.

Each theorem states its hypotheses among the following: the weights `π` and the pseudo-counts `c`
nonnegative, `∑ⱼ πⱼ = 1` where `π` must be a probability vector, every observed set of positive
mass `∑_{j ∈ Sᵢ} πⱼ > 0`, and `N + ∑ⱼ cⱼ > 0`.

## References

* Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
  analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative
  model and parameter estimation", <https://doi.org/10.7554/eLife.38070>.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory.SetObservedCategorical

variable {ι : Type*} [DecidableEq ι] {N : ℕ}

/-! ### The E-step and the M-step -/

/-- **E-step weights of set-valued observations.** For finite sets $S_1, \dots, S_N$ of
categories and real weights $\pi$ on the categories, the E-step weight of category $j$ for
observation $i$ is
$$r_{ij} = \frac{\pi_j}{\sum_{j' \in S_i} \pi_{j'}} \, \mathbf 1[j \in S_i].$$
In Lean the quotient is $0$ when its denominator is $0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display. -/
noncomputable def responsibility (S : Fin N → Finset ι) (π : ι → ℝ) (i : Fin N) (j : ι) : ℝ :=
  if j ∈ S i then π j / ∑ j' ∈ S i, π j' else 0

/-- **Expected category counts.** For finite sets $S_1, \dots, S_N$ of categories and real weights
$\pi$, the expected count of category $j$ is $E_j = \sum_{i=1}^N r_{ij}$, where
$r_{ij} = \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ is the E-step weight.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display (the sum $\sum_i Z^{(t)}_{i,(j,k)}$). -/
noncomputable def expectedCount (S : Fin N → Finset ι) (π : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, responsibility S π i j

/-- **Posterior-mode M-step.** For finite sets $S_1, \dots, S_N$ of categories, real pseudo-counts
$c$ and real weights $\pi$, the M-step is
$$\pi'_j = \frac{E_j + c_j}{N + \sum_{j'} c_{j'}},$$
where $E_j = \sum_{i=1}^N \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ is the expected
count of category $j$. In Lean the quotient is $0$ when its denominator is $0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
noncomputable def mapStep [Fintype ι] (S : Fin N → Finset ι) (c : ι → ℝ) (π : ι → ℝ) (j : ι) : ℝ :=
  (expectedCount S π j + c j) / (N + ∑ j', c j')

/-- **Complete-data likelihood of set-valued observations.** For finite sets $S_1, \dots, S_N$ of
categories, real weights $\pi$ and latent categories $z_1, \dots, z_N$, the complete-data
likelihood is
$$\prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Lemma 1 and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$. -/
noncomputable def completeLikelihood (S : Fin N → Finset ι) (π : ι → ℝ) (z : Fin N → ι) : ℝ :=
  ∏ i, if z i ∈ S i then π (z i) else 0

/-- **Observed-data posterior kernel.** For finite sets $S_1, \dots, S_N$ of categories, real
pseudo-counts $c$ and real weights $\pi$, the observed-data posterior kernel is
$$K(\pi) = \Bigl(\prod_{i=1}^N \sum_{j \in S_i} \pi_j\Bigr) \prod_j \pi_j^{c_j},$$
with Lean's real powers `Real.rpow`; for $x \ge 0$ they satisfy $x^0 = 1$ and $0^y = 0$ for
$y \ne 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 2 with the density display after it, and the display of
$P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1. -/
noncomputable def posteriorKernel [Fintype ι] (S : Fin N → Finset ι) (c : ι → ℝ) (π : ι → ℝ) : ℝ :=
  (∏ i, ∑ j ∈ S i, π j) * ∏ j, π j ^ c j

/-- **E-step weights are nonnegative.** For finite sets $S_1, \dots, S_N$ of categories and real
weights $\pi$ with $\pi_j \ge 0$ for every category $j$, every E-step weight
$r_{ij} = \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ satisfies $r_{ij} \ge 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display. -/
theorem responsibility_nonneg {S : Fin N → Finset ι} {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (i : Fin N) (j : ι) : 0 ≤ responsibility S π i j := by
  unfold responsibility
  split_ifs
  · exact div_nonneg (hπ j) (sum_nonneg fun j' _ => hπ j')
  · exact le_rfl

/-- **E-step weights vanish off the observed set.** For finite sets $S_1, \dots, S_N$ of
categories, real weights $\pi$, an observation $i$ and a category $j \notin S_i$, the E-step weight
$r_{ij}$ is $0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display. -/
theorem responsibility_of_notMem {S : Fin N → Finset ι} {π : ι → ℝ} {i : Fin N} {j : ι}
    (h : j ∉ S i) : responsibility S π i j = 0 :=
  ite_eq_right h

/-- **E-step weights sum to one.** Let $S_1, \dots, S_N$ be finite sets of categories and $\pi$
real weights, and let $i$ be an observation whose set has positive mass
$\sum_{j \in S_i} \pi_j > 0$. Then the E-step weights
$r_{ij} = \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ satisfy $\sum_j r_{ij} = 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display. -/
theorem sum_responsibility [Fintype ι] {S : Fin N → Finset ι} {π : ι → ℝ} {i : Fin N}
    (hS : 0 < ∑ j ∈ S i, π j) : ∑ j, responsibility S π i j = 1 := by
  unfold responsibility
  rw [sum_ite_mem, univ_inter, ← sum_div, div_self hS.ne']

/-- **E-step weights sum to one over the observed set.** Let $S_1, \dots, S_N$ be finite sets of
categories and $\pi$ real weights, and let $i$ be an observation with
$\sum_{j \in S_i} \pi_j > 0$. Then $\sum_{j \in S_i} r_{ij} = 1$ for the E-step weights
$r_{ij} = \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display. -/
theorem sum_mem_responsibility {S : Fin N → Finset ι} {π : ι → ℝ} {i : Fin N}
    (hS : 0 < ∑ j ∈ S i, π j) : ∑ j ∈ S i, responsibility S π i j = 1 := by
  have h : ∀ j ∈ S i, responsibility S π i j = π j / ∑ j' ∈ S i, π j' := fun j hj => by
    simp [responsibility, hj]
  rw [sum_congr rfl h, ← sum_div, div_self hS.ne']

/-- **Expected counts are nonnegative.** For finite sets $S_1, \dots, S_N$ of categories and real
weights $\pi$ with $\pi_j \ge 0$ for every category $j$, every expected count
$E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ satisfies $E_j \ge 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem expectedCount_nonneg {S : Fin N → Finset ι} {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j) (j : ι) :
    0 ≤ expectedCount S π j :=
  sum_nonneg fun i _ => responsibility_nonneg hπ i j

/-- **Expected counts sum to the number of observations.** Let $S_1, \dots, S_N$ be finite sets
of categories and $\pi$ real weights with $\sum_{j \in S_i} \pi_j > 0$ for every observation $i$.
Then the expected counts $E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$
satisfy $\sum_j E_j = N$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem sum_expectedCount [Fintype ι] {S : Fin N → Finset ι} {π : ι → ℝ}
    (hS : ∀ i, 0 < ∑ j ∈ S i, π j) :
    ∑ j, expectedCount S π j = N := by
  unfold expectedCount
  rw [sum_comm]
  simp [sum_responsibility (hS _)]

/-- **The M-step is nonnegative.** For finite sets $S_1, \dots, S_N$ of categories, real weights
$\pi$ with $\pi_j \ge 0$ and real pseudo-counts $c$ with $c_j \ge 0$ for every category $j$, every
entry $\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$ of the M-step satisfies $\pi'_j \ge 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem mapStep_nonneg [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hc : ∀ j, 0 ≤ c j) (j : ι) : 0 ≤ mapStep S c π j :=
  div_nonneg (add_nonneg (expectedCount_nonneg hπ j) (hc j))
    (add_nonneg (Nat.cast_nonneg N) (sum_nonneg fun j' _ => hc j'))

/-- **The M-step is a probability vector.** Let $S_1, \dots, S_N$ be finite sets of categories,
$\pi$ real weights with $\sum_{j \in S_i} \pi_j > 0$ for every observation $i$, and $c$ real
pseudo-counts with $N + \sum_j c_j > 0$. Then the M-step
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$ satisfies $\sum_j \pi'_j = 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem sum_mapStep [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ} (hS : ∀ i, 0 < ∑ j ∈ S i, π j)
    (hD : 0 < (N : ℝ) + ∑ j, c j) : ∑ j, mapStep S c π j = 1 := by
  unfold mapStep
  rw [← sum_div, sum_add_distrib, sum_expectedCount hS, div_self hD.ne']

/-! ### Complete-data and observed-data likelihoods -/

/-- **The observed-data likelihood is the marginal of the complete-data likelihood.** Let
$S_1, \dots, S_N$ be finite sets of categories and $\pi$ real weights. Then
$$\sum_{z} \prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} =
\prod_{i=1}^N \sum_{j \in S_i} \pi_j,$$
the sum running over all assignments $z$ of a category to each observation.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Lemma 1 and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$. -/
theorem sum_completeLikelihood [Fintype ι] (S : Fin N → Finset ι) (π : ι → ℝ) :
    ∑ z : Fin N → ι, completeLikelihood S π z = ∏ i, ∑ j ∈ S i, π j := by
  unfold completeLikelihood
  rw [show (∏ i, ∑ j ∈ S i, π j) = ∏ i, ∑ j, (if j ∈ S i then π j else 0) from
    prod_congr rfl fun i _ => by rw [sum_ite_mem, univ_inter], Fintype.prod_sum]

/-- **Complete-data likelihood as a product of powers.** Let $S_1, \dots, S_N$ be finite sets of
categories, $\pi$ real weights and $z_1, \dots, z_N$ latent categories with $z_i \in S_i$ for every
$i$. Then
$$\prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} = \prod_j \pi_j^{n_j},
\qquad n_j = \#\{i : z_i = j\}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1. -/
theorem completeLikelihood_eq_prod_pow [Fintype ι] {S : Fin N → Finset ι} (π : ι → ℝ)
    {z : Fin N → ι} (hz : ∀ i, z i ∈ S i) :
    completeLikelihood S π z = ∏ j, π j ^ #{i | z i = j} := by
  unfold completeLikelihood
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_filter] at hi
  rw [ite_eq_left (hz i), hi.2]

/-! ### The categorical law and the E-step as a conditional probability -/

section Measure

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Categorical law.** For real weights $\pi$ on a finite set of categories, the categorical
law is the measure $\sum_j \pi_j^{+} \delta_j$, where $\pi_j^{+} = \max(\pi_j, 0)$ and $\delta_j$
is the unit mass at $j$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 1. -/
noncomputable def categorical (π : ι → ℝ) : Measure ι :=
  ∑ j, ENNReal.ofReal (π j) • Measure.dirac j

omit [DecidableEq ι] in
/-- **Mass of a set under the categorical law.** For real weights $\pi$ on a finite set of
categories and every set $s$ of categories,
$\bigl(\sum_j \pi_j^{+} \delta_j\bigr)(s) = \sum_j \pi_j^{+} \mathbf 1[j \in s]$, where
$\pi_j^{+} = \max(\pi_j, 0)$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 1. -/
theorem categorical_apply (π : ι → ℝ) (s : Set ι) :
    categorical π s = ∑ j, ENNReal.ofReal (π j) * s.indicator 1 j := by
  simp [categorical, Measure.dirac_apply]

omit [DecidableEq ι] in
/-- **Mass of a finite set under the categorical law.** For real weights $\pi$ with $\pi_j \ge 0$
for every category $j$ and every finite set $s$ of categories, the categorical law
$\sum_j \pi_j \delta_j$ gives $s$ the mass $\sum_{j \in s} \pi_j$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 1. -/
theorem categorical_apply_finset {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j) (s : Finset ι) :
    categorical π (s : Set ι) = ENNReal.ofReal (∑ j ∈ s, π j) := by
  rw [categorical_apply, ENNReal.ofReal_sum_of_nonneg fun j _ => hπ j]
  rw [← sum_subset (subset_univ s)]
  · refine sum_congr rfl fun j hj => ?_
    simp [Set.indicator_of_mem (mem_coe.mpr hj)]
  · intro j _ hj
    simp [Set.indicator_of_notMem (mt mem_coe.mp hj)]

omit [DecidableEq ι] in
/-- **The categorical law is a finite measure.** For real weights $\pi$ on a finite set of
categories, the categorical law $\sum_j \max(\pi_j, 0) \, \delta_j$ has finite total mass.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 1. -/
instance (π : ι → ℝ) : IsFiniteMeasure (categorical π) :=
  ⟨by
    rw [categorical_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by by_cases h : j ∈ Set.univ <;> simp)⟩

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem setOf_forall_mem (S : Fin N → Finset ι) :
    {z : Fin N → ι | ∀ i, z i ∈ S i} = Set.univ.pi fun i => (S i : Set ι) := by
  ext z
  simp

omit [DecidableEq ι] in
/-- **Probability that every latent category lies in its observed set.** Let $\pi$ be
nonnegative weights on a finite set of categories, let $z_1, \dots, z_N$ be independent draws from
the categorical law $\sum_j \pi_j \delta_j$, and let $S_1, \dots, S_N$ be finite sets of
categories. Then
$$\mathbb P(z_i \in S_i \text{ for every } i) = \prod_{i=1}^N \sum_{j \in S_i} \pi_j.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 1 and Lemma 1. -/
theorem pi_categorical_alignable {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j) (S : Fin N → Finset ι) :
    Measure.pi (fun _ : Fin N => categorical π) {z | ∀ i, z i ∈ S i} =
      ENNReal.ofReal (∏ i, ∑ j ∈ S i, π j) := by
  rw [setOf_forall_mem, Measure.pi_pi]
  simp_rw [categorical_apply_finset hπ]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => sum_nonneg fun j _ => hπ j]

/-- **The E-step weight is a conditional probability.** Let $\pi$ be nonnegative weights on a
finite set of categories, let $z_1, \dots, z_N$ be independent draws from the categorical law
$\sum_j \pi_j \delta_j$, and let $S_1, \dots, S_N$ be finite sets of categories with
$\sum_{j \in S_i} \pi_j > 0$ for every $i$. Then for every observation $i$ and category $j$,
$$\mathbb P\bigl(z_i = j \bigm| z_{i'} \in S_{i'} \text{ for every } i'\bigr) =
\frac{\pi_j}{\sum_{j' \in S_i} \pi_{j'}} \, \mathbf 1[j \in S_i].$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step display
($Z^{(t)}_{i,(j,k)} = E(Z_{i,(j,k)} \mid \mathbf Y_i, \pi)$). -/
theorem cond_pi_categorical_eval {π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j) {S : Fin N → Finset ι}
    (hS : ∀ i, 0 < ∑ j ∈ S i, π j) (i : Fin N) (j : ι) :
    (Measure.pi fun _ : Fin N => categorical π)[|{z | ∀ i, z i ∈ S i}] {z | z i = j} =
      ENNReal.ofReal (responsibility S π i j) := by
  set T : Fin N → Finset ι := fun i' => if i' = i then S i ∩ {j} else S i' with hT
  have hset : {z : Fin N → ι | ∀ i, z i ∈ S i} ∩ {z | z i = j} =
      Set.univ.pi fun i' => (T i' : Set ι) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      mem_coe, hT]
    constructor
    · rintro ⟨h, rfl⟩ i'
      by_cases hi' : i' = i
      · subst hi'
        simp [h i']
      · simp [hi', h i']
    · intro h
      refine ⟨fun i' => ?_, ?_⟩
      · by_cases hi' : i' = i
        · subst hi'
          have := h i'
          simp only [ite_true] at this
          exact (mem_inter.mp this).1
        · simpa [hi'] using h i'
      · have := h i
        simp only [ite_true] at this
        exact mem_singleton.mp (mem_inter.mp this).2
  have hmeas : MeasurableSet {z : Fin N → ι | ∀ i, z i ∈ S i} := (Set.toFinite _).measurableSet
  rw [cond_apply hmeas, hset, Measure.pi_pi, pi_categorical_alignable hπ]
  simp_rw [categorical_apply_finset hπ]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i' _ => sum_nonneg fun j' _ => hπ j',
    mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (prod_pos fun i' _ => hS i')]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  have hrest : ∏ x ∈ univ.erase i, ∑ j' ∈ T x, π j' = ∏ x ∈ univ.erase i, ∑ j' ∈ S x, π j' :=
    prod_congr rfl fun x hx => by rw [hT]; simp [ne_of_mem_erase hx]
  rw [hrest, mul_div_mul_right _ _ (prod_pos fun x _ => hS x).ne']
  unfold responsibility
  by_cases hj : j ∈ S i
  · simp [hT, hj]
  · simp [hT, hj, inter_singleton_of_notMem hj]

end Measure

/-! ### The M-step maximizes the expected complete-data posterior kernel -/

omit [DecidableEq ι] in
/-- A weighted kernel `∏ⱼ qⱼ ^ wⱼ` over sub-probability vectors `q` is largest at `q = w / ∑ w`. -/
private theorem prod_rpow_le_prod_div_rpow [Fintype ι] {w q : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hW : 0 < ∑ j, w j) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j ≤ 1) :
    ∏ j, q j ^ w j ≤ ∏ j, (w j / ∑ j', w j') ^ w j := by
  set W := ∑ j', w j' with hWdef
  set a : ι → ℝ := fun j => w j / W with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => div_nonneg (hw j) hW.le
  have ha1 : ∑ j, a j = 1 := by
    simp only [ha]
    rw [← sum_div, div_self hW.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ a (fun j => q j / a j)
    (fun j _ => ha0 j) ha1 (fun j _ => div_nonneg (hq j) (ha0 j))
  have hsum : ∑ j, a j * (q j / a j) ≤ 1 := by
    refine le_trans (sum_le_sum fun j _ => ?_) hq1
    rcases (ha0 j).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact hq j
    · rw [mul_div_cancel₀ _ h.ne']
  have hapos : ∀ j, 0 < a j ^ a j := fun j => by
    rcases (ha0 j).eq_or_lt with h | h
    · rw [← h, Real.rpow_zero]
      exact one_pos
    · exact Real.rpow_pos_of_pos h _
  have hpos : 0 < ∏ j, a j ^ a j := prod_pos fun j _ => hapos j
  have hdiv : ∏ j, (q j / a j) ^ a j = (∏ j, q j ^ a j) / ∏ j, a j ^ a j := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => Real.div_rpow (hq j) (ha0 j) _
  have h1 : ∏ j, q j ^ a j ≤ ∏ j, a j ^ a j := by
    have := hamgm.trans hsum
    rwa [hdiv, div_le_one hpos] at this
  have h2 := Real.rpow_le_rpow (prod_nonneg fun j _ => Real.rpow_nonneg (hq j) _) h1 hW.le
  rw [← Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg (hq j) _),
    ← Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg (ha0 j) _)] at h2
  have key : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → ∏ j, (x j ^ a j) ^ W = ∏ j, x j ^ w j :=
    fun x hx => prod_congr rfl fun j _ => by
      rw [← Real.rpow_mul (hx j)]
      congr 1
      simp only [ha]
      exact div_mul_cancel₀ _ hW.ne'
  rwa [key q hq, key a ha0] at h2

/-- **The M-step maximizes the expected complete-data posterior kernel.** Let $S_1, \dots, S_N$ be
finite sets of categories, $\pi$ nonnegative weights with $\sum_{j \in S_i} \pi_j > 0$ for every
observation $i$, and $c$ nonnegative pseudo-counts with $N + \sum_j c_j > 0$. Write
$E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$ for the expected counts and
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$ for the M-step. Then for every probability vector
$q$ (nonnegative entries summing to $1$),
$$\prod_j q_j^{E_j + c_j} \le \prod_j (\pi'_j)^{E_j + c_j}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", posterior display before the E-step and M-step display. -/
theorem prod_rpow_le_prod_mapStep_rpow [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hS : ∀ i, 0 < ∑ j ∈ S i, π j) (hc : ∀ j, 0 ≤ c j)
    (hD : 0 < (N : ℝ) + ∑ j, c j) {q : ι → ℝ} (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    ∏ j, q j ^ (expectedCount S π j + c j) ≤
      ∏ j, mapStep S c π j ^ (expectedCount S π j + c j) := by
  have hW : ∑ j, (expectedCount S π j + c j) = N + ∑ j, c j := by
    rw [sum_add_distrib, sum_expectedCount hS]
  have h := prod_rpow_le_prod_div_rpow (w := fun j => expectedCount S π j + c j)
    (fun j => add_nonneg (expectedCount_nonneg hπ j) (hc j)) (hW ▸ hD) hq hq1.le
  simp only [hW] at h
  exact h

/-! ### EM ascent -/

omit [DecidableEq ι] in
/-- **The observed-data posterior kernel is nonnegative.** For finite sets $S_1, \dots, S_N$ of
categories, real pseudo-counts $c$ and real weights $\pi$ with $\pi_j \ge 0$ for every category
$j$, the kernel $K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$ satisfies
$K(\pi) \ge 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 2 with the density display after it. -/
theorem posteriorKernel_nonneg [Fintype ι] (S : Fin N → Finset ι) (c : ι → ℝ) {π : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) : 0 ≤ posteriorKernel S c π :=
  mul_nonneg (prod_nonneg fun _ _ => sum_nonneg fun j _ => hπ j)
    (prod_nonneg fun j _ => Real.rpow_nonneg (hπ j) _)

/-- The minorization behind EM ascent, for one observation. -/
private theorem mass_mul_prod_rpow_le [Fintype ι] (S : Fin N → Finset ι) (i : Fin N) {π π' : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hπ' : ∀ j, 0 ≤ π' j) (hs : 0 < ∑ j ∈ S i, π j) :
    (∑ j ∈ S i, π j) * ∏ j, π' j ^ responsibility S π i j ≤
      (∑ j ∈ S i, π' j) * ∏ j, π j ^ responsibility S π i j := by
  set s := ∑ j ∈ S i, π j with hs_def
  set r := responsibility S π i with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => responsibility_nonneg hπ i j
  have hr1 : ∑ j, r j = 1 := sum_responsibility hs
  have hamgm := Real.geom_mean_le_arith_mean_weighted univ r (fun j => π' j / r j)
    (fun j _ => hr0 j) hr1 (fun j _ => div_nonneg (hπ' j) (hr0 j))
  have hterm : ∀ j, r j * (π' j / r j) ≤ if j ∈ S i then π' j else 0 := fun j => by
    by_cases hj : j ∈ S i
    · rw [ite_eq_left hj]
      rcases (hr0 j).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact hπ' j
      · rw [mul_div_cancel₀ _ h.ne']
    · rw [ite_eq_right hj, hr, responsibility_of_notMem hj, zero_mul]
  have hsum : ∑ j, r j * (π' j / r j) ≤ ∑ j ∈ S i, π' j := by
    refine (sum_le_sum fun j _ => hterm j).trans_eq ?_
    rw [sum_ite_mem, univ_inter]
  have hrr : ∀ j, r j ^ r j = π j ^ r j / s ^ r j := fun j => by
    by_cases hj : j ∈ S i
    · have : r j = π j / s := by rw [hr]; exact ite_eq_left hj
      conv_lhs => rw [this]
      rw [Real.div_rpow (hπ j) hs.le]
      rw [← this]
    · have : r j = 0 := by rw [hr]; exact responsibility_of_notMem hj
      rw [this, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, div_one]
  have hprod_r : ∏ j, r j ^ r j = (∏ j, π j ^ r j) / s := by
    rw [prod_congr rfl fun j _ => hrr j, prod_div_distrib, ← Real.rpow_sum_of_pos hs, hr1,
      Real.rpow_one]
  have hposπ : 0 < ∏ j, π j ^ r j := prod_pos fun j _ => by
    rcases (hπ j).eq_or_lt with h | h
    · have : r j = 0 := by
        rw [hr]
        unfold responsibility
        split_ifs
        · rw [← h, zero_div]
        · rfl
      rw [this, Real.rpow_zero]
      exact one_pos
    · exact Real.rpow_pos_of_pos h _
  have hdiv : ∏ j, (π' j / r j) ^ r j = (∏ j, π' j ^ r j) / ∏ j, r j ^ r j := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j _ => Real.div_rpow (hπ' j) (hr0 j) _
  have h := hamgm.trans hsum
  rw [hdiv, hprod_r, div_div_eq_mul_div, div_le_iff₀ hposπ] at h
  linarith [h]

/-- The product over observations of the one-observation minorization. -/
private theorem prod_mass_mul_prod_rpow_le [Fintype ι] (S : Fin N → Finset ι) {π π' : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hπ' : ∀ j, 0 ≤ π' j) (hS : ∀ i, 0 < ∑ j ∈ S i, π j) :
    (∏ i, ∑ j ∈ S i, π j) * ∏ j, π' j ^ expectedCount S π j ≤
      (∏ i, ∑ j ∈ S i, π' j) * ∏ j, π j ^ expectedCount S π j := by
  have hsplit : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) →
      ∏ j, x j ^ expectedCount S π j = ∏ i, ∏ j, x j ^ responsibility S π i j :=
    fun x hx => by
      unfold expectedCount
      rw [prod_comm]
      exact prod_congr rfl fun j _ =>
        Real.rpow_sum_of_nonneg (hx j) fun i _ => responsibility_nonneg hπ i j
  rw [hsplit π' hπ', hsplit π hπ, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod₀
    (fun i _ => mul_nonneg (sum_nonneg fun j _ => hπ j)
      (prod_nonneg fun j _ => Real.rpow_nonneg (hπ' j) _))
    fun i _ => mass_mul_prod_rpow_le S i hπ hπ' (hS i)

/-- **EM ascent for the observed-data posterior.** Let $S_1, \dots, S_N$ be finite sets of
categories, $\pi$ a probability vector (nonnegative entries summing to $1$) with
$\sum_{j \in S_i} \pi_j > 0$ for every observation $i$, and $c$ nonnegative pseudo-counts with
$N + \sum_j c_j > 0$. Let $\pi'$ be the M-step
$\pi'_j = (E_j + c_j) / (N + \sum_{j'} c_{j'})$, where
$E_j = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$. Then the observed-data
posterior kernel $K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$ satisfies
$K(\pi) \le K(\pi')$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step and M-step displays. -/
theorem posteriorKernel_le_posteriorKernel_mapStep [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) (hS : ∀ i, 0 < ∑ j ∈ S i, π j)
    (hc : ∀ j, 0 ≤ c j) (hD : 0 < (N : ℝ) + ∑ j, c j) :
    posteriorKernel S c π ≤ posteriorKernel S c (mapStep S c π) := by
  set π' := mapStep S c π with hπ'_def
  have hπ' : ∀ j, 0 ≤ π' j := mapStep_nonneg hπ hc
  set E := expectedCount S π with hE
  have hE0 : ∀ j, 0 ≤ E j := expectedCount_nonneg hπ
  have hmin := prod_mass_mul_prod_rpow_le S hπ hπ' hS
  set A := ∏ i, ∑ j ∈ S i, π j
  set A' := ∏ i, ∑ j ∈ S i, π' j
  set P := ∏ j, π j ^ E j
  set P' := ∏ j, π' j ^ E j
  set C := ∏ j, π j ^ c j
  set C' := ∏ j, π' j ^ c j
  have hG : ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) →
      ∏ j, x j ^ (E j + c j) = (∏ j, x j ^ E j) * ∏ j, x j ^ c j := fun x hx => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => Real.rpow_add_of_nonneg (hx j) (hE0 j) (hc j)
  have hmax := prod_rpow_le_prod_mapStep_rpow hπ hS hc hD hπ hπ1
  rw [← hE, hG π hπ, hG π' hπ'] at hmax
  have hC : 0 ≤ C := prod_nonneg fun j _ => Real.rpow_nonneg (hπ j) _
  have hC' : 0 ≤ C' := prod_nonneg fun j _ => Real.rpow_nonneg (hπ' j) _
  have hA : 0 ≤ A := prod_nonneg fun i _ => sum_nonneg fun j _ => hπ j
  have hKK : A * C * (P' * C') ≤ A' * C' * (P * C) := by
    have := mul_le_mul_of_nonneg_right hmin (mul_nonneg hC hC')
    nlinarith [this]
  change A * C ≤ A' * C'
  have hPC : 0 ≤ P * C := mul_nonneg (prod_nonneg fun j _ => Real.rpow_nonneg (hπ j) _) hC
  rcases hPC.eq_or_lt with h0 | hpos
  · -- some `πⱼ = 0` carries positive weight; then `πⱼ ^ cⱼ = 0`
    have hP0 : P * C = 0 := h0.symm
    rw [← hG π hπ] at hP0
    obtain ⟨j, -, hj⟩ := prod_eq_zero_iff.mp hP0
    rw [Real.rpow_eq_zero_iff_of_nonneg (hπ j)] at hj
    have hEj : E j = 0 := by
      rw [hE]
      unfold expectedCount
      refine sum_eq_zero fun i _ => ?_
      unfold responsibility
      split_ifs
      · rw [hj.1, zero_div]
      · rfl
    have hcj : c j ≠ 0 := by simpa [hEj] using hj.2
    have hC0 : C = 0 := prod_eq_zero (mem_univ j) (by rw [hj.1, Real.zero_rpow hcj])
    rw [hC0, mul_zero]
    exact mul_nonneg (prod_nonneg fun i _ => sum_nonneg fun j _ => hπ' j) hC'
  · have hK0 : 0 ≤ A * C := mul_nonneg hA hC
    have h1 : A * C * (P * C) ≤ A * C * (P' * C') := mul_le_mul_of_nonneg_left hmax hK0
    exact le_of_mul_le_mul_right (h1.trans hKK) hpos

/-- **The M-step keeps every observed set of positive mass.** Let $S_1, \dots, S_N$ be finite sets
of categories, $\pi$ weights with $\pi_j \ge 0$ for every category $j$ and
$\sum_{j \in S_i} \pi_j > 0$ for every observation $i$, and $c$ pseudo-counts with $c_j \ge 0$ and
$N + \sum_j c_j > 0$. Then for every observation $i$ the M-step $\pi'$ satisfies
$\sum_{j \in S_i} \pi'_j > 0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem sum_mem_mapStep_pos [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ} (hπ : ∀ j, 0 ≤ π j)
    (hS : ∀ i, 0 < ∑ j ∈ S i, π j) (hc : ∀ j, 0 ≤ c j) (hD : 0 < (N : ℝ) + ∑ j, c j)
    (i : Fin N) : 0 < ∑ j ∈ S i, mapStep S c π j := by
  have hle : ∀ j ∈ S i, responsibility S π i j / (N + ∑ j', c j') ≤ mapStep S c π j :=
    fun j _ => by
      unfold mapStep
      refine div_le_div_of_nonneg_right ?_ hD.le
      have : responsibility S π i j ≤ expectedCount S π j :=
        single_le_sum (f := fun i => responsibility S π i j)
          (fun i _ => responsibility_nonneg hπ i j) (mem_univ i)
      linarith [hc j]
  refine lt_of_lt_of_le ?_ (sum_le_sum hle)
  rw [← sum_div, sum_mem_responsibility (hS i)]
  exact div_pos one_pos hD

/-- **The observed-data posterior is nondecreasing along EM iterates.** Let $S_1, \dots, S_N$ be
finite sets of categories, $\pi^{(0)}$ a probability vector with $\sum_{j \in S_i} \pi^{(0)}_j > 0$
for every observation $i$, and $c$ nonnegative pseudo-counts with $N + \sum_j c_j > 0$. Let
$\pi^{(t)}$ be the $t$-th iterate of the M-step
$\pi \mapsto \bigl((E_j(\pi) + c_j) / (N + \sum_{j'} c_{j'})\bigr)_j$, where
$E_j(\pi) = \sum_i \pi_j \mathbf 1[j \in S_i] / \sum_{j' \in S_i} \pi_{j'}$. Then
$t \mapsto K(\pi^{(t)})$ is nondecreasing, where
$K(\pi) = (\prod_i \sum_{j \in S_i} \pi_j) \prod_j \pi_j^{c_j}$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step and M-step displays. -/
theorem monotone_posteriorKernel_iterate [Fintype ι] {S : Fin N → Finset ι} {c π : ι → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) (hS : ∀ i, 0 < ∑ j ∈ S i, π j)
    (hc : ∀ j, 0 ≤ c j) (hD : 0 < (N : ℝ) + ∑ j, c j) :
    Monotone fun t : ℕ => posteriorKernel S c ((mapStep S c)^[t] π) := by
  have inv : ∀ t : ℕ, (∀ j, 0 ≤ (mapStep S c)^[t] π j) ∧ ∑ j, (mapStep S c)^[t] π j = 1 ∧
      ∀ i, 0 < ∑ j ∈ S i, (mapStep S c)^[t] π j := by
    intro t
    induction t with
    | zero => exact ⟨hπ, hπ1, hS⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨mapStep_nonneg ih.1 hc, sum_mapStep ih.2.2 hD,
        sum_mem_mapStep_pos ih.1 ih.2.2 hc hD⟩
  refine monotone_nat_of_le_succ fun t => ?_
  simp only [Function.iterate_succ_apply']
  exact posteriorKernel_le_posteriorKernel_mapStep (inv t).1 (inv t).2.1 (inv t).2.2 hc hD

end ProbabilityTheory.SetObservedCategorical
