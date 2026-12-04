/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SetObservedCategoricalEM
public import MathlibExt.Probability.Distributions.Dirichlet

/-!
# Dirichlet–multinomial EM for multi-mapping Hi-C read pairs

mHi-C (Zheng, Ay and Keleş 2019) divides the genome into `M` bins and indexes bin pairs by
`(j, k)` with `j < k`. Each of `N` valid Hi-C read pairs `i` aligns to a set `Sᵢ` of bin pairs
(a uni-read when `|Sᵢ| = 1`, a multi-read when `|Sᵢ| > 1`); its true origin `zᵢ` is a latent bin
pair assumed to lie in `Sᵢ`. The origins are independent categorical draws with contact
probabilities `π`, and `π` has a Dirichlet prior with parameters `γ_{(j,k)} = N · Spline(j, k) + 1`,
so that `N · Spline(j, k)` acts as pseudo-counts. The maximum a posteriori contact probabilities are
computed by the posterior-mode EM algorithm of
`MathlibExt.Probability.Statistics.SetObservedCategoricalEM`, with the bin pairs as categories.

## Main definitions

* `BinPair M`: the bin pairs `(j, k)`, `j < k`, of a genome with `M` bins.
* `alignmentIndicator`, `originIndicator`: the indicators `Y_{i,(j,k)} = 𝟙[(j, k) ∈ Sᵢ]` and
  `Z_{i,(j,k)} = 𝟙[zᵢ = (j, k)]`; `IsUniRead`, `IsMultiRead`.
* `alignmentLikelihood S i y`: the probability of the alignment vector `y` of read `i` given its
  origin, `∏_q [𝟙(y_q = 1, q ∈ Sᵢ) + 𝟙(y_q ≠ 1, q ∉ Sᵢ)]`.
* `jointLikelihood π z`: `∏ᵢ ∏_{(j,k)} π_{(j,k)} ^ Z_{i,(j,k)}`.
* `pseudoCount N spline`, `dirichletParam N spline`: `N · Spline(j, k)` and `N · Spline(j, k) + 1`.
* `contactPrior e N spline`: the Dirichlet prior on contact-probability vectors listed in the order
  of an enumeration `e` of the bin pairs.
* `mStep S N spline π`: the M-step
  `(∑ᵢ Z^{(t)}_{i,(j,k)} + N Spline(j, k)) / (N + ∑ N Spline)`, with the E-step weights
  `Z^{(t)}_{i,(j,k)} = responsibility S π i (j, k)`.
* `allocate S π i`: the bin pair whose posterior probability exceeds `1/2`, if any.

## Main results

* `alignmentLikelihood_alignmentIndicator` (**Lemma 1**): given its origin, a read shows its
  observed alignments with probability `1`; `alignmentLikelihood_eq_zero` gives probability `0` to
  every other `0`–`1` alignment vector.
* `prod_alignmentLikelihood_mul_rpow`: the joint likelihood
  `P(Y, Z | π) = ∏ᵢ ∏ [P(Yᵢ | Z_{i,(j,k)} = 1) π_{(j,k)}] ^ Z_{i,(j,k)}` equals `jointLikelihood`;
  `jointLikelihood_eq_prod_pow` writes it as `∏ π_{(j,k)} ^ ∑ᵢ Z_{i,(j,k)}`.
* `jointLikelihood_mul_prod_rpow`: likelihood times prior kernel is
  `∏ π_{(j,k)} ^ (∑ᵢ Z_{i,(j,k)} + N Spline(j, k))`; `withDensity_contactPrior` is the measure form:
  the prior weighted by the likelihood of the origins is a multiple of the Dirichlet law with
  parameters `N Spline + 1 + ∑ᵢ Z_{i,·}`.
* `mStep_of_uniReads` and `prod_rpow_le_prod_mStep_rpow_of_uniReads`: when every read is a uni-read,
  the M-step is `(∑ᵢ Z_{i,(j,k)} + N Spline(j, k)) / (N + ∑ N Spline)`, the mode of that Dirichlet
  posterior kernel over probability vectors.
* `monotone_posteriorKernel_mStep_iterate`: the observed-data posterior kernel is nondecreasing
  along the EM iterates.
* `allocate_eq_some_iff`, `allocate_eq_none_iff`, `allocate_of_isUniRead`: a read is assigned to the
  bin pair whose posterior probability exceeds `1/2`, there is at most one, and a uni-read is
  assigned to its unique bin pair.

Each theorem states its hypotheses among the following: contact probabilities `π` with
nonnegative entries (summing to `1` where a probability vector is needed), every read with an
alignable pair of positive probability, spline values `Spline(j, k) ≥ 0`, and at least one read
where the M-step denominator must be positive.

## References

* Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
  analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative
  model and parameter estimation", Eqs. 1–2 and Lemma 1, <https://doi.org/10.7554/eLife.38070>.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Finset ProbabilityTheory ProbabilityTheory.SetObservedCategorical
open scoped ENNReal

namespace Domains.Biology.Omics.HiCMultiReadAllocation

/-- **Bin pairs of a binned genome.** For a genome divided into $M$ bins labelled
$0, \dots, M - 1$, a bin pair is a pair $(j, k)$ of bins with $j < k$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first paragraph. -/
abbrev BinPair (M : ℕ) : Type := {p : Fin M × Fin M // p.1 < p.2}

variable {M N : ℕ}

/-- **Alignment indicator of a read pair.** For alignable sets $S_1, \dots, S_N$ of bin pairs, the
alignment indicator of read $i$ at the bin pair $(j, k)$ is
$Y_{i,(j,k)} = \mathbf 1[(j, k) \in S_i]$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first and second paragraphs. -/
def alignmentIndicator (S : Fin N → Finset (BinPair M)) (i : Fin N) (p : BinPair M) : ℕ :=
  if p ∈ S i then 1 else 0

/-- **Uni-read.** For alignable sets $S_1, \dots, S_N$ of bin pairs, read $i$ is a uni-read when
$|S_i| = 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first paragraph. -/
def IsUniRead (S : Fin N → Finset (BinPair M)) (i : Fin N) : Prop :=
  #(S i) = 1

/-- **Multi-read.** For alignable sets $S_1, \dots, S_N$ of bin pairs, read $i$ is a multi-read
when $|S_i| > 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first paragraph. -/
def IsMultiRead (S : Fin N → Finset (BinPair M)) (i : Fin N) : Prop :=
  1 < #(S i)

/-- **True-origin indicator.** For true origins $z_1, \dots, z_N$ of the reads, the origin
indicator of read $i$ at the bin pair $(j, k)$ is $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", second paragraph. -/
def originIndicator (z : Fin N → BinPair M) (i : Fin N) (p : BinPair M) : ℕ :=
  if z i = p then 1 else 0

/-- **Alignment likelihood given the true origin.** For alignable sets $S_1, \dots, S_N$ of bin
pairs, a read $i$ and a vector $y$ of natural numbers indexed by bin pairs,
$$P(y) = \prod_{q} \bigl[\mathbf 1(y_q = 1,\ q \in S_i) +
\mathbf 1(y_q \ne 1,\ q \notin S_i)\bigr],$$
the product running over all bin pairs $q$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", proof of Lemma 1. -/
def alignmentLikelihood (S : Fin N → Finset (BinPair M)) (i : Fin N) (y : BinPair M → ℕ) : ℝ :=
  ∏ q, ((if y q = 1 ∧ q ∈ S i then 1 else 0) + (if y q ≠ 1 ∧ q ∉ S i then 1 else 0))

/-- **Joint likelihood of alignments and true origins.** For contact probabilities $\pi$ and true
origins $z_1, \dots, z_N$,
$$P(\mathbf Y, \mathbf Z \mid \pi) = \prod_{i=1}^N \prod_{j<k} \pi_{(j,k)}^{Z_{i,(j,k)}},
\qquad Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)].$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1. -/
noncomputable def jointLikelihood (π : BinPair M → ℝ) (z : Fin N → BinPair M) : ℝ :=
  ∏ i, ∏ p, π p ^ originIndicator z i p

/-- **Spline pseudo-counts.** For $N$ reads and spline estimates $\mathrm{Spline}(j, k)$ of the
random-contact probabilities, the pseudo-count of the bin pair $(j, k)$ is
$N \cdot \mathrm{Spline}(j, k)$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", paragraph after Eq. 2. -/
def pseudoCount (N : ℕ) (spline : BinPair M → ℝ) (p : BinPair M) : ℝ :=
  N * spline p

/-- **Dirichlet parameters of the contact prior.** For $N$ reads and spline estimates
$\mathrm{Spline}(j, k)$, the Dirichlet parameter of the bin pair $(j, k)$ is
$\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", paragraph after Eq. 2. -/
def dirichletParam (N : ℕ) (spline : BinPair M → ℝ) (p : BinPair M) : ℝ :=
  N * spline p + 1

/-- **Contact-probability prior.** Let $e$ enumerate the bin pairs as $0, \dots, n$, let $N$ be the
number of reads and $\mathrm{Spline}$ the spline estimates. The contact prior is the Dirichlet
distribution $\mathrm{Dir}(\gamma_{e^{-1}(0)}, \dots, \gamma_{e^{-1}(n)})$ on $\mathbb R^{n+1}$,
with $\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$; coordinate $m$ is the contact
probability of the bin pair $e^{-1}(m)$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Eq. 2 and the density display after it. -/
noncomputable def contactPrior {n : ℕ} (e : BinPair M ≃ Fin (n + 1)) (N : ℕ)
    (spline : BinPair M → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  dirichletMeasure fun m => dirichletParam N spline (e.symm m)

/-- **M-step for Hi-C contact probabilities.** For alignable sets $S_1, \dots, S_N$ of bin pairs,
spline estimates $\mathrm{Spline}$ and contact probabilities $\pi$, the M-step is
$$\pi'_{(j,k)} = \frac{\sum_{i=1}^N Z_{i,(j,k)} + N \cdot \mathrm{Spline}(j, k)}
{N + \sum_{j'<k'} N \cdot \mathrm{Spline}(j', k')},$$
with the E-step weights
$Z_{i,(j,k)} = \pi_{(j,k)} \mathbf 1[(j, k) \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$.
In Lean each quotient is $0$ when its denominator is $0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step and M-step displays. -/
noncomputable def mStep (S : Fin N → Finset (BinPair M)) (N' : ℕ) (spline : BinPair M → ℝ)
    (π : BinPair M → ℝ) : BinPair M → ℝ :=
  mapStep S (pseudoCount N' spline) π

open scoped Classical in
/-- **Allocation of a read pair.** For alignable sets $S_1, \dots, S_N$ of bin pairs and contact
probabilities $\pi$, read $i$ is allocated to a bin pair $(j, k)$ whose E-step weight
$\pi_{(j,k)} \mathbf 1[(j, k) \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$ exceeds $1/2$ when
one exists (a chosen one), and to no bin pair (`none`) otherwise.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", last paragraph. -/
noncomputable def allocate (S : Fin N → Finset (BinPair M)) (π : BinPair M → ℝ) (i : Fin N) :
    Option (BinPair M) :=
  if h : ∃ p, 1 / 2 < responsibility S π i p then some h.choose else none

/-! ### Lemma 1 and the joint likelihood -/

/-- **Lemma 1: the observed alignments have probability one.** For alignable sets
$S_1, \dots, S_N$ of bin pairs and every read $i$, the alignment likelihood of the observed
alignment vector $Y_i = (\mathbf 1[q \in S_i])_q$ is
$\prod_q [\mathbf 1(Y_{i,q} = 1, q \in S_i) + \mathbf 1(Y_{i,q} \ne 1, q \notin S_i)] = 1$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Lemma 1. -/
theorem alignmentLikelihood_alignmentIndicator (S : Fin N → Finset (BinPair M)) (i : Fin N) :
    alignmentLikelihood S i (alignmentIndicator S i) = 1 := by
  unfold alignmentLikelihood alignmentIndicator
  refine prod_eq_one fun q _ => ?_
  by_cases hq : q ∈ S i <;> simp [hq]

/-- **Other alignment vectors have probability zero.** For alignable sets $S_1, \dots, S_N$ of bin
pairs, a read $i$ and a vector $y$ with entries in $\{0, 1\}$ that differs from the observed
alignment vector $(\mathbf 1[q \in S_i])_q$, the alignment likelihood of $y$ is $0$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", proof of Lemma 1. -/
theorem alignmentLikelihood_eq_zero {S : Fin N → Finset (BinPair M)} {i : Fin N}
    {y : BinPair M → ℕ} (hy : ∀ q, y q ≤ 1) (hne : y ≠ alignmentIndicator S i) :
    alignmentLikelihood S i y = 0 := by
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
  unfold alignmentLikelihood
  refine prod_eq_zero (mem_univ q) ?_
  unfold alignmentIndicator at hq
  have hy1 := hy q
  by_cases hS : q ∈ S i
  · simp only [hS, ite_true] at hq
    simp [hS, hq]
  · simp only [hS, ite_false] at hq
    have : y q = 1 := by omega
    simp [hS, this]

/-- **Joint likelihood through Lemma 1.** For alignable sets $S_1, \dots, S_N$ of bin pairs,
contact probabilities $\pi$ and true origins $z_1, \dots, z_N$, with
$Y_i = (\mathbf 1[q \in S_i])_q$ and $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$,
$$\prod_{i=1}^N \prod_{j<k} \bigl[P(Y_i \mid Z_{i,(j,k)} = 1) \, \pi_{(j,k)}\bigr]^{Z_{i,(j,k)}}
= \prod_{i=1}^N \prod_{j<k} \pi_{(j,k)}^{Z_{i,(j,k)}},$$
where $P(Y_i \mid Z_{i,(j,k)} = 1)$ is the alignment likelihood of $Y_i$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1. -/
theorem prod_alignmentLikelihood_mul_rpow (S : Fin N → Finset (BinPair M))
    (π : BinPair M → ℝ) (z : Fin N → BinPair M) :
    ∏ i, ∏ p, (alignmentLikelihood S i (alignmentIndicator S i) * π p) ^ originIndicator z i p =
      jointLikelihood π z := by
  simp only [alignmentLikelihood_alignmentIndicator, one_mul, jointLikelihood]

/-- **Joint likelihood as a product of powers.** For contact probabilities $\pi$ and true origins
$z_1, \dots, z_N$, with $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$,
$$\prod_{i=1}^N \prod_{j<k} \pi_{(j,k)}^{Z_{i,(j,k)}} =
\prod_{j<k} \pi_{(j,k)}^{\sum_{i=1}^N Z_{i,(j,k)}}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", posterior display before the E-step. -/
theorem jointLikelihood_eq_prod_pow (π : BinPair M → ℝ) (z : Fin N → BinPair M) :
    jointLikelihood π z = ∏ p, π p ^ ∑ i, originIndicator z i p := by
  unfold jointLikelihood
  rw [prod_comm]
  exact prod_congr rfl fun p _ => prod_pow_eq_pow_sum _ _ _

/-- **The joint likelihood is the complete-data likelihood.** For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ and true origins $z_1, \dots, z_N$
with $z_i \in S_i$ for every read $i$,
$$\prod_{i=1}^N \mathbf 1[z_i \in S_i] \, \pi_{z_i} =
\prod_{i=1}^N \prod_{j<k} \pi_{(j,k)}^{Z_{i,(j,k)}}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", Lemma 1 and the display of $P(\mathbf Y, \mathbf Z \mid \pi)$. -/
theorem completeLikelihood_eq_jointLikelihood {S : Fin N → Finset (BinPair M)}
    (π : BinPair M → ℝ) {z : Fin N → BinPair M} (hz : ∀ i, z i ∈ S i) :
    completeLikelihood S π z = jointLikelihood π z := by
  unfold completeLikelihood jointLikelihood originIndicator
  refine prod_congr rfl fun i _ => ?_
  rw [ite_eq_left (hz i), prod_eq_single (z i)]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · simp

/-- **Likelihood times prior kernel.** For contact probabilities $\pi$ with nonnegative entries,
spline estimates with $\mathrm{Spline}(j, k) \ge 0$ for every bin pair, $N$ reads and true origins
$z_1, \dots, z_N$, with $Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)]$ and
$\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$,
$$\Bigl(\prod_{i=1}^N \prod_{j<k} \pi_{(j,k)}^{Z_{i,(j,k)}}\Bigr)
\prod_{j<k} \pi_{(j,k)}^{\gamma_{(j,k)} - 1} =
\prod_{j<k} \pi_{(j,k)}^{\sum_{i=1}^N Z_{i,(j,k)} + N \cdot \mathrm{Spline}(j, k)}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", posterior display before the E-step. -/
theorem jointLikelihood_mul_prod_rpow {π : BinPair M → ℝ} (hπ : ∀ p, 0 ≤ π p)
    {spline : BinPair M → ℝ} (hspline : ∀ p, 0 ≤ spline p) (z : Fin N → BinPair M) :
    jointLikelihood π z * ∏ p, π p ^ (dirichletParam N spline p - 1) =
      ∏ p, π p ^ ((∑ i, originIndicator z i p : ℕ) + N * spline p) := by
  rw [jointLikelihood_eq_prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [Real.rpow_add_of_nonneg (hπ p) (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg N) (hspline p)), Real.rpow_natCast]
  congr 2
  unfold dirichletParam
  ring

/-- **Dirichlet–multinomial conjugacy for the contact prior.** Let $e$ enumerate the bin pairs as
$0, \dots, n$, let $N$ be the number of reads, let the spline estimates satisfy
$\mathrm{Spline}(j, k) \ge 0$ for every bin pair, and let $z_1, \dots, z_N$ be true origins, with
counts $n_{(j,k)} = \sum_{i=1}^N Z_{i,(j,k)}$ and
$\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$.
The contact prior $\mathrm{Dir}(\gamma \circ e^{-1})$ weighted by the likelihood
$\theta \mapsto \prod_m \max(\theta_m, 0)^{n_{e^{-1}(m)}}$ of the origins equals
$$\frac{B(\gamma \circ e^{-1} + n \circ e^{-1})}{B(\gamma \circ e^{-1})}\,
\mathrm{Dir}(\gamma \circ e^{-1} + n \circ e^{-1}),$$
where $B$ is the multivariate Beta function; the posterior parameters are
$N \cdot \mathrm{Spline}(j, k) + 1 + n_{(j,k)}$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", posterior display before the E-step. -/
theorem withDensity_contactPrior {n : ℕ} (e : BinPair M ≃ Fin (n + 1))
    {spline : BinPair M → ℝ} (hspline : ∀ p, 0 ≤ spline p) (z : Fin N → BinPair M) :
    (contactPrior e N spline).withDensity
        (fun θ => ∏ m, ENNReal.ofReal (θ m) ^ ∑ i, originIndicator z i (e.symm m)) =
      ENNReal.ofReal
          (multiBeta (fun m => dirichletParam N spline (e.symm m) +
              ((∑ i, originIndicator z i (e.symm m) : ℕ) : ℝ)) /
            multiBeta fun m => dirichletParam N spline (e.symm m)) •
        dirichletMeasure fun m => dirichletParam N spline (e.symm m) +
          ((∑ i, originIndicator z i (e.symm m) : ℕ) : ℝ) :=
  withDensity_prod_pow_dirichletMeasure
    (fun m => by
      unfold dirichletParam
      have := hspline (e.symm m)
      positivity)
    fun m => ∑ i, originIndicator z i (e.symm m)

/-- **The prior density factor is the joint likelihood.** Let $e$ enumerate the bin pairs as
$0, \dots, n$ and let $z_1, \dots, z_N$ be true origins. For every vector $\theta$ with nonnegative
entries,
$$\prod_m \theta_m^{\sum_i Z_{i,e^{-1}(m)}} =
\prod_{i=1}^N \prod_{j<k} \theta_{e(j,k)}^{Z_{i,(j,k)}},$$
the product on the left taken in $[0, \infty]$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", display of $P(\mathbf Y, \mathbf Z \mid \pi)$ after Lemma 1. -/
theorem prod_ofReal_pow_eq_jointLikelihood {n : ℕ} (e : BinPair M ≃ Fin (n + 1))
    (z : Fin N → BinPair M) {θ : Fin (n + 1) → ℝ} (hθ : ∀ m, 0 ≤ θ m) :
    ∏ m, ENNReal.ofReal (θ m) ^ ∑ i, originIndicator z i (e.symm m) =
      ENNReal.ofReal (jointLikelihood (fun p => θ (e p)) z) := by
  rw [jointLikelihood_eq_prod_pow, ENNReal.ofReal_prod_of_nonneg fun p _ => pow_nonneg (hθ _) _]
  refine (Fintype.prod_equiv e.symm _ _ fun m => ?_).symm.trans rfl |>.symm
  · rw [ENNReal.ofReal_pow (hθ _)]
    simp

/-! ### The M-step -/

/-- **M-step from uni-reads only.** Let $S_1, \dots, S_N$ be alignable sets of bin pairs with
$S_i = \{z_i\}$ for every read $i$ (every read a uni-read), let $\pi$ be contact probabilities with
$\pi_{z_i} > 0$ for every $i$, and let $\mathrm{Spline}$ be spline estimates. Then the M-step is
$$\pi'_{(j,k)} = \frac{\sum_{i=1}^N Z_{i,(j,k)} + N \cdot \mathrm{Spline}(j, k)}
{N + \sum_{j'<k'} N \cdot \mathrm{Spline}(j', k')}, \qquad Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)].$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", M-step display. -/
theorem mStep_of_uniReads {S : Fin N → Finset (BinPair M)} {z : Fin N → BinPair M}
    (hS : ∀ i, S i = {z i}) {π : BinPair M → ℝ} (hπ : ∀ i, 0 < π (z i))
    (spline : BinPair M → ℝ) (p : BinPair M) :
    mStep S N spline π p =
      (((∑ i, originIndicator z i p : ℕ) : ℝ) + N * spline p) / (N + ∑ q, N * spline q) := by
  unfold mStep mapStep expectedCount pseudoCount
  congr 2
  push_cast
  refine sum_congr rfl fun i _ => ?_
  unfold responsibility originIndicator
  rw [hS i, sum_singleton]
  by_cases h : z i = p
  · subst h
    simp [(hπ i).ne']
  · simp [Ne.symm h, h]

/-- **The uni-read M-step is the Dirichlet posterior mode.** Let $S_1, \dots, S_N$ be alignable
sets of bin pairs with $S_i = \{z_i\}$ for every read $i$, $N \ge 1$, $\pi$ contact probabilities
with nonnegative entries and $\pi_{z_i} > 0$ for every $i$, and spline estimates with
$\mathrm{Spline}(j, k) \ge 0$. Write $n_{(j,k)} = \sum_{i=1}^N \mathbf 1[z_i = (j, k)]$ and
$\pi'$ for the M-step. Then for every probability vector $q$ on the bin pairs,
$$\prod_{j<k} q_{(j,k)}^{n_{(j,k)} + N \cdot \mathrm{Spline}(j, k)} \le
\prod_{j<k} (\pi'_{(j,k)})^{n_{(j,k)} + N \cdot \mathrm{Spline}(j, k)}.$$

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", posterior display before the E-step and M-step display. -/
theorem prod_rpow_le_prod_mStep_rpow_of_uniReads {S : Fin N → Finset (BinPair M)}
    {z : Fin N → BinPair M} (hS : ∀ i, S i = {z i}) (hN : 0 < N) {π : BinPair M → ℝ}
    (hπ0 : ∀ p, 0 ≤ π p) (hπ : ∀ i, 0 < π (z i)) {spline : BinPair M → ℝ}
    (hspline : ∀ p, 0 ≤ spline p) {q : BinPair M → ℝ} (hq : ∀ p, 0 ≤ q p)
    (hq1 : ∑ p, q p = 1) :
    ∏ p, q p ^ (((∑ i, originIndicator z i p : ℕ) : ℝ) + N * spline p) ≤
      ∏ p, mStep S N spline π p ^ (((∑ i, originIndicator z i p : ℕ) : ℝ) + N * spline p) := by
  have hE : ∀ p, expectedCount S π p = ((∑ i, originIndicator z i p : ℕ) : ℝ) := fun p => by
    unfold expectedCount
    push_cast
    refine sum_congr rfl fun i _ => ?_
    unfold responsibility originIndicator
    rw [hS i, sum_singleton]
    by_cases h : z i = p
    · subst h
      simp [(hπ i).ne']
    · simp [Ne.symm h, h]
  have hmass : ∀ i, 0 < ∑ p ∈ S i, π p := fun i => by
    rw [hS i, sum_singleton]
    exact hπ i
  have hD : 0 < (N : ℝ) + ∑ p, pseudoCount N spline p :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN)
      (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg N) (hspline p))
  have h := prod_rpow_le_prod_mapStep_rpow hπ0 hmass
    (fun p => mul_nonneg (Nat.cast_nonneg N) (hspline p)) hD hq hq1
  simp only [hE] at h
  exact h

/-- **EM iterates do not decrease the Hi-C posterior.** Let $S_1, \dots, S_N$ be alignable sets of
bin pairs with $N \ge 1$, $\pi^{(0)}$ a probability vector of contact probabilities with
$\sum_{(j,k) \in S_i} \pi^{(0)}_{(j,k)} > 0$ for every read $i$, and spline estimates with
$\mathrm{Spline}(j, k) \ge 0$. Let $\pi^{(t)}$ be the $t$-th iterate of the M-step. Then
$t \mapsto K(\pi^{(t)})$ is nondecreasing, where
$$K(\pi) = \Bigl(\prod_{i=1}^N \sum_{(j,k) \in S_i} \pi_{(j,k)}\Bigr)
\prod_{j<k} \pi_{(j,k)}^{N \cdot \mathrm{Spline}(j, k)}$$
is the observed-data likelihood times the kernel of the prior
$\mathrm{Dir}(N \cdot \mathrm{Spline} + 1)$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", E-step and M-step displays. -/
theorem monotone_posteriorKernel_mStep_iterate {S : Fin N → Finset (BinPair M)} (hN : 0 < N)
    {π : BinPair M → ℝ} (hπ : ∀ p, 0 ≤ π p) (hπ1 : ∑ p, π p = 1)
    (hS : ∀ i, 0 < ∑ p ∈ S i, π p) {spline : BinPair M → ℝ} (hspline : ∀ p, 0 ≤ spline p) :
    Monotone fun t : ℕ =>
      posteriorKernel S (pseudoCount N spline) ((mStep S N spline)^[t] π) :=
  monotone_posteriorKernel_iterate hπ hπ1 hS
    (fun p => mul_nonneg (Nat.cast_nonneg N) (hspline p))
    (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hN)
      (sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg N) (hspline p)))

/-! ### Allocation of multi-reads -/

/-- **At most one bin pair has posterior probability exceeding one half.** For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ with nonnegative entries and a read
$i$ with $\sum_{(j,k) \in S_i} \pi_{(j,k)} > 0$, if the E-step weights of read $i$ at bin pairs
$p$ and $p'$ both exceed $1/2$, then $p = p'$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", last paragraph. -/
theorem eq_of_half_lt_responsibility {S : Fin N → Finset (BinPair M)} {π : BinPair M → ℝ}
    (hπ : ∀ p, 0 ≤ π p) {i : Fin N} (hS : 0 < ∑ p ∈ S i, π p) {p p' : BinPair M}
    (hp : 1 / 2 < responsibility S π i p) (hp' : 1 / 2 < responsibility S π i p') : p = p' := by
  by_contra hne
  have hsum := sum_responsibility (S := S) (π := π) hS
  have hle : responsibility S π i p + responsibility S π i p' ≤ ∑ q, responsibility S π i q := by
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun q _ _ => responsibility_nonneg hπ i q
  linarith

/-- **Allocation to the bin pair whose posterior probability exceeds one half.** For alignable sets
$S_1, \dots, S_N$ of bin pairs, contact probabilities $\pi$ with nonnegative entries and a read
$i$ with $\sum_{(j,k) \in S_i} \pi_{(j,k)} > 0$, read $i$ is allocated to the bin pair $p$ exactly
when its E-step weight
$\pi_p \mathbf 1[p \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$ exceeds $1/2$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", last paragraph. -/
theorem allocate_eq_some_iff {S : Fin N → Finset (BinPair M)} {π : BinPair M → ℝ}
    (hπ : ∀ p, 0 ≤ π p) {i : Fin N} (hS : 0 < ∑ p ∈ S i, π p) (p : BinPair M) :
    allocate S π i = some p ↔ 1 / 2 < responsibility S π i p := by
  classical
  unfold allocate
  constructor
  · intro h
    split_ifs at h with hex
    · rw [Option.some_inj] at h
      exact h ▸ hex.choose_spec
  · intro hp
    have hex : ∃ p, 1 / 2 < responsibility S π i p := ⟨p, hp⟩
    rw [dite_eq_left hex, Option.some_inj]
    exact eq_of_half_lt_responsibility hπ hS hex.choose_spec hp

/-- **Unallocated reads.** For alignable sets $S_1, \dots, S_N$ of bin pairs, contact
probabilities $\pi$ and a read $i$, read $i$ is allocated to no bin pair exactly when every
E-step weight of read $i$ is at most $1/2$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", last paragraph. -/
theorem allocate_eq_none_iff (S : Fin N → Finset (BinPair M)) (π : BinPair M → ℝ) (i : Fin N) :
    allocate S π i = none ↔ ∀ p, responsibility S π i p ≤ 1 / 2 := by
  classical
  unfold allocate
  split_ifs with hex
  · simp only [false_iff, not_forall, not_le]
    exact hex
  · push Not at hex
    simpa using hex

/-- **A uni-read is allocated to its bin pair.** For alignable sets $S_1, \dots, S_N$ of bin pairs,
contact probabilities $\pi$ with nonnegative entries and a uni-read $i$ with $S_i = \{p\}$ and
$\pi_p > 0$, read $i$ is allocated to $p$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first and last paragraphs. -/
theorem allocate_of_isUniRead {S : Fin N → Finset (BinPair M)} {π : BinPair M → ℝ}
    (hπ : ∀ p, 0 ≤ π p) {i : Fin N} {p : BinPair M} (hSi : S i = {p}) (hp : 0 < π p) :
    allocate S π i = some p := by
  have hmass : 0 < ∑ q ∈ S i, π q := by rw [hSi, sum_singleton]; exact hp
  rw [allocate_eq_some_iff hπ hmass]
  unfold responsibility
  rw [hSi, sum_singleton, ite_eq_left (mem_singleton_self p), div_self hp.ne']
  norm_num

/-- **Uni-reads have a single alignable bin pair.** For alignable sets $S_1, \dots, S_N$ of bin
pairs, read $i$ is a uni-read, $|S_i| = 1$, exactly when $S_i = \{p\}$ for some bin pair $p$.

Source: Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances
analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model
and parameter estimation", first paragraph. -/
theorem isUniRead_iff_exists {S : Fin N → Finset (BinPair M)} {i : Fin N} :
    IsUniRead S i ↔ ∃ p, S i = {p} :=
  card_eq_one

end Domains.Biology.Omics.HiCMultiReadAllocation
