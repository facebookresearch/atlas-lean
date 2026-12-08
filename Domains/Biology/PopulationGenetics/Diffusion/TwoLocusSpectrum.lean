/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Probability.Distributions.Multinomial
public import MathlibExt.Probability.PoissonWeakConvergence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The two-locus frequency spectrum and its composite likelihood

Ragsdale and Gutenkunst (2017, Methods) infer demographic history from pairs of biallelic loci.
The left locus carries the alleles `A` and `a`, the right locus `B` and `b`, with `A` and `B`
derived. A population has the haplotypes `AB`, `Ab`, `aB` and `ab` at frequencies `x 0`, `x 1`,
`x 2` and `1 - x 0 - x 1 - x 2` (the source's `x_1`, `x_2`, `x_3`), which range over the
tetrahedron `x i ≥ 0`, `x 0 + x 1 + x 2 ≤ 1`. Time `τ` is measured in units of `2 N_A`
generations, `N_A` being the ancestral population size; `ν τ = N(τ) / N_A` is the relative
population size and `ρ = 4 N_A r` the population-scaled recombination rate. The density `φ` of
the two-locus frequencies evolves by their Equation 2, which they cite as Equation 3 of Hill and
Robertson (1966):

  `∂φ/∂τ = ½ ∑_i ∂²/∂x_i² (x_i (1 - x_i) φ / ν(τ)) - ∑_{i<j} ∂²/∂x_i∂x_j (x_i x_j φ / ν(τ))`
  `        + ρ / 2 [∂/∂x_1 (D φ) - ∂/∂x_2 (D φ) - ∂/∂x_3 (D φ)]`,

with `D = x_1 (1 - x_1 - x_2 - x_3) - x_2 x_3` the linkage disequilibrium. For a sample of `n`
haplotypes, the expected two-locus spectrum `F_{i,j,k}`, the expected number of pairs of
polymorphic sites with `i` copies of `AB`, `j` of `Ab` and `k` of `aB` in the sample, is
proportional to the integral of `φ` against the multinomial sampling probabilities (their
Equation 1). Pairs of loci are binned by recombination distance. Treating the pairs of a bin as
independent, the observed counts `D_i` of the spectrum's entries are Poisson with the model's
means `M_i` (their Equation 4), and the composite likelihood multiplies over the bins (their
Equation 5). The mutation rate `θ` scales a bin's model spectrum as `θ²`, so that, with `M̃` the
spectrum at `θ = 1`, the maximum-likelihood mutation rate of a bin is
`θ̂ = (∑ D_i / ∑ M̃_i)^{1/2}`.

## Main definitions

* `hillRobertsonOperator`: the right-hand side of Equation 2.
* `SolvesHillRobertsonEquation`: the classical solutions of Equation 2 on the open tetrahedron.
* `twoLocusSpectrum`: the integral of Equation 1.
* `binLikelihood`, `compositeLikelihood`: the Poisson likelihoods of Equations 4 and 5.

## Main results

* `linkageDiseq_haplotypeFreq`: the linkage disequilibrium `x_AB x_ab - x_Ab x_aB` of the four
  haplotype frequencies is `x_1 (1 - x_1 - x_2 - x_3) - x_2 x_3`.
* `twoLocusSpectrum_of_lt`: the spectrum vanishes when `i + j + k > n`.
* `binLikelihood_eq`: the bin likelihood as the product of the Poisson probabilities.
* `isMaxOn_binLikelihood_iff`: the maximum-likelihood mutation rate of a bin is `θ̂`.

## Implementation notes

* **The influx of new pairs of sites is not formalized.** New pairs of polymorphic sites arise
  when a mutation occurs at one locus while the other is polymorphic, at a total rate
  proportional to `θ²`. Ragsdale and Gutenkunst treat this influx numerically: they inject density
  into Equation 2 along the `Ab` and `aB` axes, proportional to `f θ / Δ` with `f` the
  single-locus density and `Δ` the smallest interior point of their grid (Methods, "Extension of
  the PRF to two loci", and their File S1). The paper gives the influx no continuum form.
  `SolvesHillRobertsonEquation` contains neither this influx nor any boundary condition. The
  `θ²` scaling of the model spectrum that the influx gives is a hypothesis of
  `isMaxOn_binLikelihood_iff`: the bin's means are `θ² M̃_i`.
* **The constant of Equation 1.** The source defines the expected spectrum only up to a
  constant factor (`F_{i,j,k} ∝ ∭ …`). `twoLocusSpectrum` is the integral itself.
* **Sampling.** The integrand's sampling probability is `ProbabilityTheory.multinomialReal` with
  the four haplotype frequencies `haplotypeFreq x` and counts `haplotypeCounts n i j k`. For
  `i + j + k ≤ n` it is `n! / (i! j! k! (n - i - j - k)!) x_1^i x_2^j x_3^k
  (1 - x_1 - x_2 - x_3)^{n-i-j-k}`, as in Equation 1. For `i + j + k > n` the counts, with
  natural subtraction, do not sum to `n`, and it is `0`.
* **Poisson probabilities.** The likelihoods take the means in `ℝ≥0`, as rates of the Poisson
  law `MathlibExt.Probability.PoissonWeakConvergence.poissonProbMeasure`, and the counts in
  `ℕ`.
* **The hypotheses for `θ̂`.** Without `∑ M̃_i > 0`, or without `D_i = 0` whenever `M̃_i = 0`,
  the bin likelihood can be constant in `θ`, and then every rate maximizes it (see the tests).
  The source states `θ̂` without them.

## References

* A. P. Ragsdale and R. N. Gutenkunst, *Inferring demographic history using two-locus
  statistics*, Genetics 206 (2017), 1037–1048, doi:10.1534/genetics.117.201251, PMC5499162:
  Methods, Equations 1, 2, 4 and 5 and the maximum-likelihood value of `θ`.
* W. G. Hill and A. Robertson, *The effect of linkage on limits to artificial selection*,
  Genet. Res. 8 (1966), 269–294 (cited by Ragsdale and Gutenkunst for Equation 2).
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum

open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq)
open MathlibExt.Probability.PoissonWeakConvergence (poissonProbMeasure)
open MetaMathlibExt (partialDeriv)

/-! ### Haplotype frequencies and counts -/

-- The frequencies of the haplotypes `AB`, `Ab`, `aB` and `ab` given those of the first three, as
-- a function of the alleles at the two loci (`true` for `A` and `B`), the convention of
-- `MathlibExt.Biology.PopulationGenetics.Linkage`.
def haplotypeFreq (x : Fin 3 → ℝ) : Bool × Bool → ℝ
  | (true, true) => x 0
  | (true, false) => x 1
  | (false, true) => x 2
  | (false, false) => 1 - x 0 - x 1 - x 2

-- The counts `i`, `j`, `k` and `n - (i + j + k)` of the haplotypes `AB`, `Ab`, `aB` and `ab` in a
-- sample of `n` haplotypes, in the same convention.
def haplotypeCounts (n i j k : ℕ) : Bool × Bool → ℕ
  | (true, true) => i
  | (true, false) => j
  | (false, true) => k
  | (false, false) => n - (i + j + k)

-- The linkage disequilibrium `x_AB x_ab - x_Ab x_aB` of the four haplotype frequencies is
-- `x_1 (1 - x_1 - x_2 - x_3) - x_2 x_3`.
theorem linkageDiseq_haplotypeFreq (x : Fin 3 → ℝ) :
    linkageDiseq (haplotypeFreq x) = x 0 * (1 - x 0 - x 1 - x 2) - x 1 * x 2 := by
  simp only [linkageDiseq, haplotypeFreq]

/-! ### The two-locus diffusion -/

/-- **Forward operator of the two-locus diffusion.** For a relative population size $\nu$, a
population-scaled recombination rate $\rho$ and a density $\varphi$ on haplotype frequencies
$x = (x_1, x_2, x_3)$, the frequencies of $AB$, $Ab$ and $aB$ (`x 0`, `x 1` and `x 2`), that of
$ab$ being $1 - x_1 - x_2 - x_3$, it is

$$\frac12\sum_{i=1}^{3}\partial_{x_i}^2\!\left(\frac{x_i(1-x_i)}{\nu}\varphi\right) -
  \sum_{1\le i<j\le 3}\partial_{x_i}\partial_{x_j}\!\left(\frac{x_ix_j}{\nu}\varphi\right) +
  \frac{\rho}{2}\Big[\partial_{x_1}(D\varphi) - \partial_{x_2}(D\varphi) -
  \partial_{x_3}(D\varphi)\Big]$$

at $x$, where $D = x_{AB}x_{ab} - x_{Ab}x_{aB} = x_1(1 - x_1 - x_2 - x_3) - x_2x_3$ is the linkage
disequilibrium (`linkageDiseq` of the four haplotype frequencies) and $\partial_{x_i}$ is the
coordinate partial derivative `MetaMathlibExt.partialDeriv`, which is $0$ where the function is
not differentiable along the axis. Lean's $a / 0 = 0$ makes the first two sums $0$ when
$\nu = 0$.

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, "Two-locus diffusion approximation",
Equation 2. -/
noncomputable def hillRobertsonOperator (ν ρ : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2) * ∑ i, partialDeriv (partialDeriv (fun y => y i * (1 - y i) / ν * φ y) i) i x -
    ∑ i, ∑ j ∈ Ioi i, partialDeriv (partialDeriv (fun y => y i * y j / ν * φ y) j) i x +
    ρ / 2 * (partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * φ y) 0 x -
      partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * φ y) 1 x -
      partialDeriv (fun y => linkageDiseq (haplotypeFreq y) * φ y) 2 x)

/-- **Classical solutions of the two-locus diffusion equation.** Let the relative population
size $\nu(\tau)$ depend on the time $\tau$, let $\rho$ be the population-scaled recombination
rate and $I$ a set of times. A family $\varphi(\tau, \cdot)$ of densities on haplotype
frequencies $x = (x_1, x_2, x_3)$ solves the two-locus diffusion equation at the times of $I$
when, for every $\tau \in I$, $\varphi(\tau, \cdot)$ is twice continuously differentiable on the
open tetrahedron $x_1, x_2, x_3 > 0$, $x_1 + x_2 + x_3 < 1$, and, at every point $x$ of it, the
function $s \mapsto \varphi(s, x)$ has at $s = \tau$ the derivative
`hillRobertsonOperator (ν τ) ρ (φ τ) x`, that is,

$$\partial_\tau\varphi = \frac12\sum_{i=1}^{3}\partial_{x_i}^2\!\left(\frac{x_i(1-x_i)}{\nu(\tau)}
  \varphi\right) - \sum_{1\le i<j\le 3}\partial_{x_i}\partial_{x_j}\!\left(\frac{x_ix_j}{\nu(\tau)}
  \varphi\right) + \frac{\rho}{2}\Big[\partial_{x_1}(D\varphi) - \partial_{x_2}(D\varphi) -
  \partial_{x_3}(D\varphi)\Big],$$

with $D = x_1(1 - x_1 - x_2 - x_3) - x_2x_3$.

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, "Two-locus diffusion approximation",
Equation 2. -/
def SolvesHillRobertsonEquation (ν : ℝ → ℝ) (ρ : ℝ) (I : Set ℝ)
    (φ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ τ ∈ I, ContDiffOn ℝ 2 (φ τ) {x | (∀ l, 0 < x l) ∧ x 0 + x 1 + x 2 < 1} ∧
    ∀ x : Fin 3 → ℝ, (∀ l, 0 < x l) → x 0 + x 1 + x 2 < 1 →
      HasDerivAt (fun s => φ s x) (hillRobertsonOperator (ν τ) ρ (φ τ) x) τ

/-! ### The sample spectrum -/

/-- **Two-locus sample frequency spectrum.** For a density $\varphi$ on haplotype frequencies
$x = (x_1, x_2, x_3)$, the frequencies of $AB$, $Ab$ and $aB$, a sample size $n$ and counts
$i, j, k$ with $i + j + k \le n$, it is the integral over the tetrahedron
$x_1, x_2, x_3 \ge 0$, $x_1 + x_2 + x_3 \le 1$,

$$\iiint \varphi(x)\binom{n}{i,j,k}x_1^ix_2^jx_3^k(1 - x_1 - x_2 - x_3)^{n-i-j-k}
  \,dx_1\,dx_2\,dx_3,$$

with $\binom{n}{i,j,k} = \frac{n!}{i!\,j!\,k!\,(n-i-j-k)!}$: the integral of $\varphi$ against
the multinomial probability (`ProbabilityTheory.multinomialReal`) that $n$ haplotypes drawn with
the frequencies $x_1, x_2, x_3, 1 - x_1 - x_2 - x_3$ comprise $i$ of $AB$, $j$ of $Ab$, $k$ of
$aB$ and the others of $ab$. For $i + j + k > n$ it is $0$. The integral is for Lebesgue measure
and is $0$ when its integrand is not integrable.

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, Equation 1, which gives the expected
two-locus spectrum as proportional to this integral. -/
noncomputable def twoLocusSpectrum (φ : (Fin 3 → ℝ) → ℝ) (n i j k : ℕ) : ℝ :=
  ∫ x in {x : Fin 3 → ℝ | (∀ l, 0 ≤ x l) ∧ x 0 + x 1 + x 2 ≤ 1},
    φ x * ProbabilityTheory.multinomialReal n (haplotypeFreq x) (haplotypeCounts n i j k)

-- No sample of `n` haplotypes has more than `n`: the spectrum vanishes for `i + j + k > n`.
theorem twoLocusSpectrum_of_lt (φ : (Fin 3 → ℝ) → ℝ) {n i j k : ℕ} (h : n < i + j + k) :
    twoLocusSpectrum φ n i j k = 0 := by
  have hs : ∑ g, haplotypeCounts n i j k g ≠ n := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, haplotypeCounts]
    omega
  simp [twoLocusSpectrum, ProbabilityTheory.multinomialReal, hs]

/-! ### The composite likelihood -/

/-- **Poisson likelihood of a recombination bin.** For model means $M_i \ge 0$ and observed counts
$D_i \in \mathbb{N}$ of the finitely many entries $i$ of a bin's two-locus spectrum, it is

$$\prod_i e^{-M_i}\frac{M_i^{D_i}}{D_i!},$$

the product over the entries of the probabilities that a Poisson variable of mean $M_i$
(`MathlibExt.Probability.PoissonWeakConvergence.poissonProbMeasure`) takes the value $D_i$.

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, "Composite likelihood estimation and
demographic inference", Equation 4. -/
noncomputable def binLikelihood {ι : Type*} [Fintype ι] (M : ι → ℝ≥0) (D : ι → ℕ) : ℝ :=
  ∏ i, (poissonProbMeasure (M i) : Measure ℝ).real {(D i : ℝ)}

/-- **Composite likelihood of binned two-locus spectra.** For finitely many recombination bins $b$
with model means $M_{b,i} \ge 0$ and observed counts $D_{b,i} \in \mathbb{N}$ of the finitely
many entries $i$ of their two-locus spectra, it is

$$\prod_b\prod_i e^{-M_{b,i}}\frac{M_{b,i}^{D_{b,i}}}{D_{b,i}!},$$

the product over the bins of their Poisson likelihoods (`binLikelihood`).

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, "Composite likelihood estimation and
demographic inference", Equation 5. -/
noncomputable def compositeLikelihood {β ι : Type*} [Fintype β] [Fintype ι]
    (M : β → ι → ℝ≥0) (D : β → ι → ℕ) : ℝ :=
  ∏ b, binLikelihood (M b) (D b)

-- The bin likelihood as the product of the Poisson probabilities `e^{-M_i} M_i^{D_i} / D_i!`.
theorem binLikelihood_eq {ι : Type*} [Fintype ι] (M : ι → ℝ≥0) (D : ι → ℕ) :
    binLikelihood M D = ∏ i, Real.exp (-(M i : ℝ)) * (M i : ℝ) ^ D i / (D i).factorial := by
  simp only [binLikelihood,
    MathlibExt.Probability.PoissonWeakConvergence.poissonProbMeasure_real_singleton]

/-! ### The maximum-likelihood mutation rate -/

-- For `S > 0`, `u ↦ u ^ T e^{-u S}` on `u ≥ 0` takes its largest value at `u = T / S`, and only
-- there.
private theorem pow_mul_exp_le {S u : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (T : ℕ) :
    u ^ T * Real.exp (-(u * S)) ≤ (T / S) ^ T * Real.exp (-(T : ℝ)) ∧
      (u ^ T * Real.exp (-(u * S)) = (T / S) ^ T * Real.exp (-(T : ℝ)) → u = T / S) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, Real.exp_zero, zero_div]
    refine ⟨Real.exp_le_one_iff.2 (by nlinarith), fun h => ?_⟩
    have h0 : -(u * S) = 0 := by rwa [Real.exp_eq_one_iff] at h
    have : u * S = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hS.ne'
  · have hT0 : (0 : ℝ) < T := Nat.cast_pos.2 hT
    set x := u * S / T with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hu hS.le) hT0.le
    have hu_eq : u = (T / S) * x := by
      rw [hx]
      field_simp
    have hexp : Real.exp (x - 1) ^ T * Real.exp (-(u * S)) = Real.exp (-(T : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [hx]
      field_simp
      ring
    have hTS : 0 ≤ (T / S : ℝ) ^ T := pow_nonneg (div_nonneg hT0.le hS.le) T
    have hkey : u ^ T * Real.exp (-(u * S)) =
        (T / S) ^ T * (x ^ T * Real.exp (-(u * S))) := by
      rw [hu_eq, mul_pow]
      ring
    have hle : x ≤ Real.exp (x - 1) := by
      have := Real.add_one_le_exp (x - 1)
      linarith
    refine ⟨?_, fun h => ?_⟩
    · rw [hkey, ← hexp]
      refine mul_le_mul_of_nonneg_left ?_ hTS
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hle T) (Real.exp_pos _).le
    · by_contra hne
      have hx1 : x ≠ 1 := by
        intro h1
        apply hne
        rw [hu_eq, h1, mul_one]
      have hlt : x < Real.exp (x - 1) := by
        have := Real.add_one_lt_exp (sub_ne_zero.2 hx1)
        linarith
      have hTSpos : 0 < (T / S : ℝ) ^ T := pow_pos (div_pos hT0 hS) T
      have hstrict : u ^ T * Real.exp (-(u * S)) < (T / S) ^ T * Real.exp (-(T : ℝ)) := by
        rw [hkey, ← hexp]
        refine mul_lt_mul_of_pos_left ?_ hTSpos
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hx0 hT.ne') (Real.exp_pos _)
      exact hstrict.ne h

/-- **Maximum-likelihood mutation rate of a recombination bin.** Let the finitely many entries $i$
of a bin's two-locus spectrum have, at the mutation rate $\theta \ge 0$, the model means
$\theta^2\tilde M_i$, where $\tilde M_i \ge 0$ is the bin's model spectrum at $\theta = 1$, and
observed counts $D_i \in \mathbb{N}$. Suppose that $\sum_i \tilde M_i > 0$ and that $D_i = 0$
whenever $\tilde M_i = 0$. Then a rate $\theta \ge 0$ maximizes the bin's Poisson likelihood
$\prod_i e^{-\theta^2\tilde M_i}(\theta^2\tilde M_i)^{D_i}/D_i!$ (`binLikelihood`) over all rates
$\theta \ge 0$ if and only if

$$\theta = \hat\theta = \left(\frac{\sum_i D_i}{\sum_i \tilde M_i}\right)^{1/2}.$$

Source: A. P. Ragsdale and R. N. Gutenkunst, "Inferring demographic history using two-locus
statistics", Genetics 206 (2017), 1037–1048, Methods, "Composite likelihood estimation and
demographic inference", which gives $\hat\theta$ as the maximum-likelihood value of $\theta$, with
$\tilde M$ the model spectrum with $\theta$ set to one. The hypotheses on $\tilde M$ and $D$ and the
uniqueness of the maximizer are derived here. -/
theorem isMaxOn_binLikelihood_iff {ι : Type*} [Fintype ι] (M : ι → ℝ≥0) (D : ι → ℕ)
    (hM : 0 < ∑ i, M i) (hD : ∀ i, M i = 0 → D i = 0) (θ : ℝ≥0) :
    IsMaxOn (fun t : ℝ≥0 => binLikelihood (fun i => t ^ 2 * M i) D) Set.univ θ ↔
      θ = NNReal.sqrt ((∑ i, (D i : ℝ≥0)) / ∑ i, M i) := by
  set S : ℝ := ∑ i, (M i : ℝ) with hSdef
  set T : ℕ := ∑ i, D i with hTdef
  set C : ℝ := ∏ i, (M i : ℝ) ^ D i / (D i).factorial with hCdef
  have hS : 0 < S := by
    rw [hSdef, ← NNReal.coe_sum]
    exact_mod_cast hM
  have hC : 0 < C := by
    refine prod_pos fun i _ => div_pos ?_ (Nat.cast_pos.2 (Nat.factorial_pos _))
    rcases eq_or_ne (M i) 0 with h | h
    · rw [hD i h, pow_zero]
      exact one_pos
    · exact pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) _
  -- The likelihood at the rate `t` is `C (t²)^T e^{-t² S}`.
  have hform : ∀ t : ℝ≥0, binLikelihood (fun i => t ^ 2 * M i) D =
      C * (((t : ℝ) ^ 2) ^ T * Real.exp (-((t : ℝ) ^ 2 * S))) := by
    intro t
    rw [binLikelihood_eq, hCdef, hTdef, hSdef, ← prod_pow_eq_pow_sum, mul_sum, ← sum_neg_distrib,
      Real.exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    push_cast
    rw [mul_pow]
    ring
  -- The maximizing value of `t²` is `T / S`.
  have hhat : ((NNReal.sqrt ((∑ i, (D i : ℝ≥0)) / ∑ i, M i) : ℝ≥0) : ℝ) ^ 2 = T / S := by
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_sum, hTdef,
      hSdef]
    push_cast
    rfl
  rw [isMaxOn_univ_iff]
  constructor
  · intro hmax
    have h1 := hmax (NNReal.sqrt ((∑ i, (D i : ℝ≥0)) / ∑ i, M i))
    simp only [hform, hhat] at h1
    have h2 := (pow_mul_exp_le hS (sq_nonneg (θ : ℝ)) T)
    have heq : ((θ : ℝ) ^ 2) ^ T * Real.exp (-((θ : ℝ) ^ 2 * S)) =
        ((T : ℝ) / S) ^ T * Real.exp (-(T : ℝ)) := by
      have h3 : ((T : ℝ) / S) ^ T * Real.exp (-(T / S * S)) =
          ((T : ℝ) / S) ^ T * Real.exp (-(T : ℝ)) := by
        rw [div_mul_cancel₀ _ hS.ne']
      rw [h3] at h1
      exact le_antisymm h2.1 (le_of_mul_le_mul_left h1 hC)
    have hθ := h2.2 heq
    rw [← hhat] at hθ
    have : (θ : ℝ) = (NNReal.sqrt ((∑ i, (D i : ℝ≥0)) / ∑ i, M i) : ℝ) :=
      (pow_left_inj₀ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) two_ne_zero).1 hθ
    exact NNReal.coe_injective this
  · rintro rfl t
    simp only [hform, hhat]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have h3 : ((T : ℝ) / S) ^ T * Real.exp (-(T / S * S)) =
        ((T : ℝ) / S) ^ T * Real.exp (-(T : ℝ)) := by
      rw [div_mul_cancel₀ _ hS.ne']
    rw [h3]
    exact (pow_mul_exp_le hS (sq_nonneg (t : ℝ)) T).1

end Domains.Biology.PopulationGenetics.Diffusion.TwoLocusSpectrum
