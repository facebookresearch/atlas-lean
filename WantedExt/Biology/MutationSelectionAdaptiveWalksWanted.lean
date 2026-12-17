/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Mutation, selection and adaptive walks

Seven statements to prove about the balance of mutation and selection, in six groups. The
exact hypotheses and conclusions are in the docstrings of the statements.

1. **Kingman's house-of-cards equilibrium.** The house-of-cards recursion, with mutation
   probability $u$ and a mutant fitness distribution $q$ on $[0, 1]$ whose essential supremum
   is $1$, has exactly one equilibrium. When $u$ is below the critical value
   $u_c = \bigl(\int q(dx) / (1 - x)\bigr)^{-1}$, the equilibrium has an atom of mass
   $1 - u / u_c$ at the maximal fitness $1$.
2. **Orr's snowball theorem.** Two lineages that have diverged by $K$ substitutions have
   exactly $\binom{K}{m} (2^m - m - 1)$ untested $m$-locus allelic combinations. If the
   untested pairs are incompatibilities independently, each with probability $p$, the number
   of pairwise incompatibilities is binomial with mean $p K (K - 1) / 2$.
3. **Gillespie–Orr extreme-value theory.** For fitnesses in the Gumbel domain of attraction,
   the normalized spacings between the top fitnesses converge to independent exponentials,
   and Orr's transition probabilities of an adaptive walk converge to a limit that does not
   depend on the fitness law.
4. **Gillespie's within-generation variance.** The expected allele frequency among the
   offspring has a correction of order $1 / N$ that involves the offspring-number variances.
5. **Gillespie's episodic molecular clock.** The index of dispersion of a compound renewal
   substitution process converges to $v_B / m_B + m_B v_\tau / m_\tau^2$.
6. **Deterministic mutation hypothesis.** The asexual equilibrium mean fitness is $e^{-U}$
   times the fitness of the least-loaded class. Under truncation selection with threshold
   $k_c$, the sexual mean fitness tends to $1$ as $k_c \to \infty$, and it exceeds $2 e^{-U}$
   for all large $k_c$ when $U > \log 2$.

## References

- J. F. C. Kingman, *A simple model for the balance between selection and mutation*,
  J. Appl. Probab. 15 (1978), 1–12 (not read; unverified). Credited for the house-of-cards
  statement.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley, 2000,
  Chapter IV (not read; unverified). Credited for the house-of-cards statement.
- H. A. Orr, *The population genetics of speciation: the evolution of hybrid
  incompatibilities*, Genetics 139 (1995), 1805–1813 (not read; unverified). Credited for the
  snowball statement.
- J. H. Gillespie, *Molecular evolution over the mutational landscape*, Evolution 38 (1984),
  1116–1129 (not read; unverified). Credited for the spacing part of the extreme-value
  statement.
- H. A. Orr, *The population genetics of adaptation: the adaptation of DNA sequences*,
  Evolution 56 (2002), 1317–1330 (not read; unverified). Credited for the transition part of
  the extreme-value statement.
- J. H. Gillespie, *Natural selection for within-generation variance in offspring number*,
  Genetics 76 (1974), 601–606 (not read; unverified). Credited for the variance statement.
- J. H. Gillespie, *The molecular clock may be an episodic clock*, Proc. Natl. Acad. Sci. USA
  81 (1984), 8009–8013 (not read; unverified). Credited for the episodic clock statement.
- M. Kimura and T. Maruyama, *The mutational load with epistatic gene interactions in
  fitness*, Genetics 54 (1966), 1337–1351 (not read; unverified). Credited for the asexual
  mean fitness statement.
- A. S. Kondrashov, *Deleterious mutations and the evolution of sexual reproduction*, Nature
  336 (1988), 435–440 (not read; unverified). Credited for the asexual mean fitness statement,
  the truncation-selection model and the sexual threshold statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.MutationSelectionAdaptiveWalksWanted

/-! ## Kingman's house-of-cards model -/

/-- **Kingman's house-of-cards equilibrium and condensation, as a statement to prove.**

Let $0 < u < 1$ be the mutation probability, and let $q$, the fitness distribution of new
mutants, be a probability measure on $\mathbb{R}$ with $q(\mathbb{R} \setminus [0, 1]) = 0$
and $q((1 - \varepsilon, \infty)) > 0$ for every $\varepsilon > 0$; so $q$ lives on $[0, 1]$
and has essential supremum $1$. For a probability measure $p$ on $\mathbb{R}$ with
$p(\mathbb{R} \setminus [0, 1]) = 0$ and mean fitness $\bar w_p = \int y \, p(dy)$, one
generation of the house-of-cards recursion gives the measure
$$T(p)(dx) = \frac{1 - u}{\bar w_p} \, x \, p(dx) + u \, q(dx).$$
Call such a $p$ an equilibrium when $T(p) = p$. Put
$$I = \int \frac{q(dx)}{1 - x} \in [0, \infty],$$
where the integrand is $+\infty$ for $x \ge 1$, so that an atom of $q$ at $1$ makes $I$
infinite; the critical mutation probability is $u_c = 1 / I$, and the product $u I$ is taken
in $[0, \infty]$. Then the following four statements hold.

1. (Uniqueness.) There is exactly one equilibrium.
2. (Mean fitness bound.) Every equilibrium $p$ has $\bar w_p \ge 1 - u$.
3. (Above the threshold.) If $u I \ge 1$, then every equilibrium $p$ has density
   $x \mapsto u \bar w_p / (\bar w_p - (1 - u) x)$ with respect to $q$, and
   $$\int \frac{u \bar w_p}{\bar w_p - (1 - u) x} \, q(dx) = 1.$$
4. (Condensation.) If $u I < 1$, then every equilibrium $p$ has $\bar w_p = 1 - u$ and
   $$p(dx) = \frac{u}{1 - x} \, q(dx) + (1 - u I) \, \delta_1(dx),$$
   where $\delta_1$ is the unit point mass at $1$; moreover $p(\{1\}) = 1 - u I > 0$, and $p$
   is not absolutely continuous with respect to $q$.

Throughout, a density is replaced by $0$ where it is negative, and a quotient whose
denominator vanishes is read as $0$.

Source: credited to J. F. C. Kingman, *A simple model for the balance between selection and
mutation*, J. Appl. Probab. 15 (1978), 1–12 (not read; unverified), and to R. Bürger, *The
Mathematical Theory of Selection, Recombination, and Mutation*, Wiley, 2000, Chapter IV
(not read; unverified). Which of statements 1 to 4 each work contains, and under which
hypotheses, has not been checked; the exact form above is this file's formulation. -/
theorem_wanted kingman_house_of_cards_equilibrium
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : q (Set.Icc 0 1)ᶜ = 0) (hsup : ∀ ε : ℝ, 0 < ε → 0 < q (Set.Ioi (1 - ε))) :
    let I : ℝ≥0∞ := ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂q
    let hocStep : Measure ℝ → Measure ℝ := fun p =>
      ENNReal.ofReal ((1 - u) / ∫ y, y ∂p) • p.withDensity (fun x => ENNReal.ofReal x) +
        ENNReal.ofReal u • q
    let IsEq : Measure ℝ → Prop := fun p =>
      IsProbabilityMeasure p ∧ p (Set.Icc 0 1)ᶜ = 0 ∧ hocStep p = p
    (∃! p : Measure ℝ, IsEq p) ∧
    (∀ p, IsEq p → 1 - u ≤ ∫ x, x ∂p) ∧
    (1 ≤ ENNReal.ofReal u * I → ∀ p, IsEq p →
      p = q.withDensity (fun x =>
        ENNReal.ofReal (u * (∫ y, y ∂p) / ((∫ y, y ∂p) - (1 - u) * x))) ∧
      ∫ x, u * (∫ y, y ∂p) / ((∫ y, y ∂p) - (1 - u) * x) ∂q = 1) ∧
    (ENNReal.ofReal u * I < 1 → ∀ p, IsEq p →
      ∫ x, x ∂p = 1 - u ∧
      p = q.withDensity (fun x => ENNReal.ofReal (u / (1 - x))) +
        (1 - ENNReal.ofReal u * I) • Measure.dirac (1 : ℝ) ∧
      p {1} = 1 - ENNReal.ofReal u * I ∧ 0 < p {1} ∧ ¬ p ≪ q)

/-! ## Orr's snowball theorem -/

/-- **Orr's snowball theorem for Dobzhansky–Muller incompatibilities, as a statement to
prove.**

Two lineages, labeled $1$ and $2$, descend from a common ancestor. Let $K \ge 0$, and let $K$
substitutions occur at the distinct loci $0, 1, \dots, K - 1$, in this order, substitution $i$
in lineage $\ell(i) \in \{1, 2\}$; let $k_1$ and $k_2$ be the numbers of substitutions in
lineages $1$ and $2$. For $0 \le t \le K$, after the first $t$ substitutions the genome of
lineage $c$ carries the derived allele at the loci $i < t$ with $\ell(i) = c$, and the
ancestral allele at every other locus. An $m$-locus allelic combination is a pair $(S, D)$ of
a set $S$ of $m$ loci and a subset $D \subseteq S$, the loci of $S$ that carry the derived
allele. The combination is untested if there are no lineage $c$ and time $0 \le t \le K$ such
that $D$ is exactly the set of loci of $S$ at which the genome of lineage $c$ after $t$
substitutions carries the derived allele. Let $\mathcal{U}_m$ be the set of untested
$m$-locus combinations.

Let $(\Omega, P)$ be a probability space and $p$ a real number, and for every pair $c$ of sets
of loci let $A_c \subseteq \Omega$ be a set, the event that $c$ is an incompatibility. Assume
that the sets $A_c$ with $c \in \mathcal{U}_2$ are measurable, mutually independent events,
each of probability $p$, and let $X(\omega)$ be the number of $c \in \mathcal{U}_2$ with
$\omega \in A_c$. Then the following four statements hold.

1. (Untested combinations.) For every $m \ge 0$,
   $|\mathcal{U}_m| = \binom{K}{m} (2^m - m - 1)$.
2. (Kinds of untested pairs.) Exactly $k_1 k_2$ pairs $(S, D) \in \mathcal{U}_2$ have
   $D = S$, and exactly $\binom{k_1}{2} + \binom{k_2}{2}$ have $D \ne S$.
3. (Binomial law.) For every integer $j \ge 0$,
   $$P(X = j) = \binom{\binom{K}{2}}{j} p^j (1 - p)^{\binom{K}{2} - j},$$
   where the exponent $\binom{K}{2} - j$ is replaced by $0$ when it is negative.
4. (Mean.) $\mathbb{E}[X] = p K (K - 1) / 2$.

Source: credited to H. A. Orr, *The population genetics of speciation: the evolution of hybrid
incompatibilities*, Genetics 139 (1995), 1805–1813 (not read; unverified). Which of
statements 1 to 4 that work contains, and under which hypotheses, has not been checked; the
encoding of combinations as pairs $(S, D)$, the test through the genomes of both lineages at
all times, and the exact form above are this file's formulation. -/
theorem_wanted orr_snowball_theorem
    (K : ℕ) (ℓ : Fin K → Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (A : Finset (Fin K) × Finset (Fin K) → Set Ω) :
    let untestedSet : ℕ → Finset (Finset (Fin K) × Finset (Fin K)) := fun m =>
      Finset.univ.filter fun SD =>
        SD.1.card = m ∧ SD.2 ⊆ SD.1 ∧
          ∀ c : Bool, ∀ t : Fin (K + 1),
            SD.2 ≠ SD.1.filter fun (i : Fin K) => i.1 < t.1 ∧ ℓ i = c
    let k₁ := (Finset.univ.filter fun i => ℓ i = true).card
    let k₂ := (Finset.univ.filter fun i => ℓ i = false).card
    let numIncompat : Ω → ℕ := fun ω =>
      ∑ c ∈ untestedSet 2, (A c).indicator (fun _ => (1 : ℕ)) ω
    (∀ c ∈ untestedSet 2, MeasurableSet (A c)) →
    iIndepSet (fun c : {c // c ∈ untestedSet 2} => A c.1) P →
    (∀ c ∈ untestedSet 2, (P (A c)).toReal = p) →
    (∀ m : ℕ, (untestedSet m).card = K.choose m * (2 ^ m - m - 1)) ∧
    ((untestedSet 2).filter fun SD => SD.2 = SD.1).card = k₁ * k₂ ∧
    ((untestedSet 2).filter fun SD => SD.2 ≠ SD.1).card =
      k₁.choose 2 + k₂.choose 2 ∧
    (∀ j : ℕ, P {ω | numIncompat ω = j} =
      ENNReal.ofReal (((K.choose 2).choose j : ℝ) * p ^ j * (1 - p) ^ (K.choose 2 - j))) ∧
    ∫ ω, (numIncompat ω : ℝ) ∂P = p * ((K : ℝ) * ((K : ℝ) - 1) / 2)

/-! ## Gillespie–Orr extreme-value theory of the mutational landscape -/

/-- **Gillespie–Orr extreme-value theorem for adaptive walks, as a statement to prove.**

Let $(\Omega, P)$ be a probability space and let $W_0, W_1, W_2, \dots$ be independent,
identically distributed real random variables on it, the fitnesses of the competing alleles.
Assume that the law of $W_0$ is in the Gumbel domain of attraction: there are real numbers
$a_n > 0$ and $b_n$ such that, for every real $x$,
$$P(W_0 \le a_n x + b_n)^n \to \exp(-e^{-x}) \quad (n \to \infty).$$
For $n \ge 0$ and $k \ge 1$ let $W^{(n)}_k$ be the $k$-th largest of the values
$W_0, \dots, W_{n-1}$, counted with multiplicity, and $0$ when $k > n$. Let $E_0, E_1, \dots$
be independent random variables on a probability space $(\Omega', Q)$, each exponential with
mean $1$. Then the following two statements hold.

1. (Exponential spacings.) For every $r \ge 0$, the random vector
   $$\left( \frac{W^{(n)}_{k+1} - W^{(n)}_{k+2}}{a_n} \right)_{0 \le k < r}$$
   converges in distribution, as $n \to \infty$, to the random vector
   $(E_k / (k + 1))_{0 \le k < r}$.
2. (Transition probabilities.) For all integers $1 \le j < i$, as $n \to \infty$,
   $$\mathbb{E}\left[ \frac{W^{(n)}_j - W^{(n)}_i}
     {\sum_{l=1}^{i-1} (W^{(n)}_l - W^{(n)}_i)} \right]
   \to \frac{1}{i - 1} \sum_{k=j}^{i-1} \frac{1}{k}.$$

A quotient whose denominator vanishes is read as $0$.

Source: credited to J. H. Gillespie, *Molecular evolution over the mutational landscape*,
Evolution 38 (1984), 1116–1129 (not read; unverified), for statement 1, and to H. A. Orr,
*The population genetics of adaptation: the adaptation of DNA sequences*, Evolution 56 (2002),
1317–1330 (not read; unverified), for statement 2. In statement 2 the expected quotient stands
for Orr's probability that an adaptive walk moves from the allele of fitness rank $i$ to the
allele of rank $j$ when fixation probabilities are proportional to selection coefficients;
that modeling step is not part of the statement. Which hypotheses the two works use has not
been checked; the exact form above is this file's formulation. -/
theorem_wanted gillespie_orr_extreme_value_landscape
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W : ℕ → Ω → ℝ) (hindep : iIndepFun W P) (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hgumbel : ∀ x : ℝ, Tendsto (fun n : ℕ => (P {ω | W 0 ω ≤ a n * x + b n}).toReal ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-x)))))
    (E : ℕ → Ω' → ℝ) (hEindep : iIndepFun E Q) (hElaw : ∀ k, HasLaw (E k) (expMeasure 1) Q) :
    let rankedW : ℕ → ℕ → Ω → ℝ := fun n k ω =>
      (((List.range n).map (fun i => W i ω)).mergeSort (fun x y => decide (y ≤ x))).getD
        (k - 1) 0
    (∀ r : ℕ, TendstoInDistribution
      (fun n ω => fun k : Fin r =>
        (rankedW n ((k : ℕ) + 1) ω - rankedW n ((k : ℕ) + 2) ω) / a n)
      atTop (fun ω => fun k : Fin r => E (k : ℕ) ω / ((k : ℝ) + 1)) (fun _ => P) Q) ∧
    ∀ i j : ℕ, 1 ≤ j → j < i →
      Tendsto (fun n : ℕ => ∫ ω,
          (rankedW n j ω - rankedW n i ω) /
            ∑ l ∈ Finset.Ico 1 i, (rankedW n l ω - rankedW n i ω) ∂P)
        atTop (𝓝 (1 / ((i : ℝ) - 1) * ∑ k ∈ Finset.Ico j i, 1 / (k : ℝ)))

/-! ## Gillespie's within-generation variance penalty -/

/-- **Gillespie's within-generation variance theorem, as a statement to prove.**

A haploid population of size $N$ has $n_N$ carriers of allele $0$ and $N - n_N$ carriers of
allele $1$, where $n_N \le N$ for every $N \ge 0$ and $n_N / N \to x$ as $N \to \infty$; put
$x_N = n_N / N$. On a probability space $(\Omega, P)$, let $\xi_{i,k}$, for $i \in \{0, 1\}$
and $k \ge 0$, be mutually independent, nonnegative, square integrable random variables such
that $\xi_{i,k}$ has the law of $\xi_{i,0}$ for every $k$; $\xi_{i,k}$ is the offspring number
of the $k$-th carrier of allele $i$. Let $\mu_i$ and $\sigma_i^2$ be the mean and the variance
of $\xi_{i,0}$, assume $\mu_0 > 0$ and $\mu_1 > 0$, and put
$\bar w(y) = y \mu_0 + (1 - y) \mu_1$. Let
$$F_N = \frac{\sum_{k < n_N} \xi_{0,k}}
  {\sum_{k < n_N} \xi_{0,k} + \sum_{k < N - n_N} \xi_{1,k}}$$
be the frequency of allele $0$ among the offspring. Then the following two statements hold as
$N \to \infty$.

1. (Expansion to order $1 / N$.)
   $$\mathbb{E}[F_N] - x_N = \frac{x_N (1 - x_N) (\mu_0 - \mu_1)}{\bar w(x_N)}
     - \frac{x (1 - x) (\mu_1 \sigma_0^2 - \mu_0 \sigma_1^2)}{N \, \bar w(x)^3} + o(1 / N).$$
2. (Equal means.) If $\mu_0 = \mu_1$, then
   $$N (\mathbb{E}[F_N] - x_N) \to -\frac{x (1 - x) (\sigma_0^2 - \sigma_1^2)}{\mu_0^2}.$$

A quotient whose denominator vanishes is read as $0$; in particular $x_0 = 0$, and $F_N = 0$
when there are no offspring.

Source: credited to J. H. Gillespie, *Natural selection for within-generation variance in
offspring number*, Genetics 76 (1974), 601–606 (not read; unverified). The statement concerns
the allele frequency among the offspring, before any sampling of the next generation; whether
that work states it in this form, and under which hypotheses, has not been checked, and the
exact form above is this file's formulation. -/
theorem_wanted gillespie_within_generation_variance_penalty
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin 2 → ℕ → Ω → ℝ) (hindep : iIndepFun (fun ik : Fin 2 × ℕ => ξ ik.1 ik.2) P)
    (hident : ∀ i k, IdentDistrib (ξ i k) (ξ i 0) P P)
    (hnonneg : ∀ i k ω, 0 ≤ ξ i k ω) (hL2 : ∀ i, MemLp (ξ i 0) 2 P)
    (hμ : ∀ i, 0 < ∫ ω, ξ i 0 ω ∂P) (x : ℝ) (n : ℕ → ℕ) (hn : ∀ N, n N ≤ N)
    (hnx : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 x)) :
    let μ : Fin 2 → ℝ := fun i => ∫ ω, ξ i 0 ω ∂P
    let σ2 : Fin 2 → ℝ := fun i => variance (ξ i 0) P
    let xN : ℕ → ℝ := fun N => (n N : ℝ) / N
    let wbar : ℝ → ℝ := fun y => y * μ 0 + (1 - y) * μ 1
    let X' : ℕ → Ω → ℝ := fun N ω =>
      (∑ k ∈ Finset.range (n N), ξ 0 k ω) /
        (∑ k ∈ Finset.range (n N), ξ 0 k ω + ∑ k ∈ Finset.range (N - n N), ξ 1 k ω)
    Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N -
        xN N * (1 - xN N) * (μ 0 - μ 1) / wbar (xN N))) atTop
      (𝓝 (-(x * (1 - x) * (μ 1 * σ2 0 - μ 0 * σ2 1) / wbar x ^ 3))) ∧
    (μ 0 = μ 1 → Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N)) atTop
      (𝓝 (-(x * (1 - x) * (σ2 0 - σ2 1) / μ 0 ^ 2))))

/-! ## Gillespie's overdispersed molecular clock -/

/-- **Gillespie's episodic molecular clock theorem, as a statement to prove.**

On a probability space $(\Omega, P)$, let $(\tau_k, B_k)$, for $k \ge 0$, be independent,
identically distributed pairs of random variables, with $\tau_k$ real and $B_k$ a nonnegative
integer: selective episode $k$ occurs at time $\tau_0 + \dots + \tau_k$ and produces a burst of
$B_k$ substitutions. Assume that $\tau_k > 0$ at every sample point for every $k$, that
$\tau_0$ and $B_0$ are independent and square integrable, and that $m_B = \mathbb{E}[B_0] > 0$;
let $m_\tau$ and $v_\tau$ be the mean and the variance of $\tau_0$, and $v_B$ the variance of
$B_0$. For real $t$ let $M_t$ be the largest integer $k \ge 0$ with
$\tau_0 + \dots + \tau_{k-1} \le t$, and $M_t = 0$ when there is no largest such $k$; let
$N_t = B_0 + \dots + B_{M_t - 1}$ be the number of substitutions by time $t$. Then the
following three statements hold.

1. (Index of dispersion.) As $t \to \infty$,
   $$\frac{\operatorname{Var}(N_t)}{\mathbb{E}[N_t]} \to \frac{v_B}{m_B}
     + m_B \frac{v_\tau}{m_\tau^2}.$$
2. (Strict neutrality.) If $B_k = 1$ at every sample point for every $k$, and $\tau_0$ is
   exponential with rate $r > 0$, then for every $t > 0$ the law of $N_t$ is Poisson with mean
   $r t$, and $\operatorname{Var}(N_t) / \mathbb{E}[N_t] = 1$.
3. (Poisson episodes.) If $\tau_0$ is exponential with rate $r > 0$, then
   $$\frac{v_B}{m_B} + m_B \frac{v_\tau}{m_\tau^2} = \frac{\mathbb{E}[B_0^2]}{m_B} \ge 1,$$
   with strict inequality if and only if $P(B_0 \ge 2) > 0$.

Source: credited to J. H. Gillespie, *The molecular clock may be an episodic clock*,
Proc. Natl. Acad. Sci. USA 81 (1984), 8009–8013 (not read; unverified), for the episodic model
and statement 1. Statements 2 and 3 are the cases with exponential waiting times; whether that
work states them, and under which hypotheses, has not been checked, and the exact form above
is this file's formulation. -/
theorem_wanted gillespie_overdispersed_molecular_clock
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hindep : iIndepFun (fun k ω => (τ k ω, B k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (τ k ω, B k ω)) (fun ω => (τ 0 ω, B 0 ω)) P P)
    (hτB : IndepFun (τ 0) (B 0) P) (hτpos : ∀ k ω, 0 < τ k ω)
    (hτL2 : MemLp (τ 0) 2 P) (hBL2 : MemLp (fun ω => (B 0 ω : ℝ)) 2 P)
    (hBpos : 0 < ∫ ω, (B 0 ω : ℝ) ∂P) :
    let nEpisodes : ℝ → Ω → ℕ := fun t ω => sSup {k : ℕ | ∑ j ∈ Finset.range k, τ j ω ≤ t}
    let nSubs : ℝ → Ω → ℕ := fun t ω => ∑ k ∈ Finset.range (nEpisodes t ω), B k ω
    let N : ℝ → Ω → ℝ := fun t ω => (nSubs t ω : ℝ)
    let mτ := ∫ ω, τ 0 ω ∂P
    let vτ := variance (τ 0) P
    let mB := ∫ ω, (B 0 ω : ℝ) ∂P
    let vB := variance (fun ω => (B 0 ω : ℝ)) P
    Tendsto (fun t => variance (N t) P / ∫ ω, N t ω ∂P) atTop
      (𝓝 (vB / mB + mB * (vτ / mτ ^ 2))) ∧
    ((∀ k ω, B k ω = 1) → ∀ r : ℝ, 0 < r → HasLaw (τ 0) (expMeasure r) P →
      ∀ t : ℝ, 0 < t →
        HasLaw (fun ω => nSubs t ω) (poissonMeasure (r * t).toNNReal) P ∧
        variance (N t) P / ∫ ω, N t ω ∂P = 1) ∧
    (∀ r : ℝ, 0 < r → HasLaw (τ 0) (expMeasure r) P →
      vB / mB + mB * (vτ / mτ ^ 2) = (∫ ω, (B 0 ω : ℝ) ^ 2 ∂P) / mB ∧
      1 ≤ vB / mB + mB * (vτ / mτ ^ 2) ∧
      (1 < vB / mB + mB * (vτ / mτ ^ 2) ↔ 0 < P {ω | 2 ≤ B 0 ω}))

/-! ## Kondrashov's deterministic mutation hypothesis -/

/-- **Kimura–Maruyama asexual equilibrium mean fitness, as a statement to prove.**

Let $U$ be a real number, the mean number of new deleterious mutations per genome and
generation, and let $(w_k)_{k \ge 0}$ and $(p_k)_{k \ge 0}$ be real sequences: $w_k$ is the
fitness of a genome carrying $k$ deleterious mutations, and $p_k$ is the frequency of such
genomes in an infinite asexual population. Assume that the series
$\bar w = \sum_{k \ge 0} w_k p_k$ converges absolutely and that $\bar w > 0$. One generation
of selection followed by Poisson mutation with mean $U$ turns $p$ into
$$p'_k = \sum_{j=0}^{k} \frac{w_j p_j}{\bar w} \, e^{-U} \frac{U^{k-j}}{(k-j)!}.$$
If $p'_k = p_k$ for every $k$, and $m$ is such that $p_m > 0$ and $p_j = 0$ for every $j < m$,
then $\bar w = w_m e^{-U}$.

Source: credited to M. Kimura and T. Maruyama, *The mutational load with epistatic gene
interactions in fitness*, Genetics 54 (1966), 1337–1351 (not read; unverified), and to
A. S. Kondrashov, *Deleterious mutations and the evolution of sexual reproduction*, Nature 336
(1988), 435–440 (not read; unverified). Whether these works state the result in this form,
and under which hypotheses, has not been checked; the statement for arbitrary real sequences,
with no sign or normalization condition, is this file's formulation. -/
theorem_wanted asexual_equilibrium_mean_fitness
    (U : ℝ) (w p : ℕ → ℝ) (hw : 0 < ∑' i, w i * p i) (m : ℕ) (hm : 0 < p m)
    (hbelow : ∀ j < m, p j = 0) :
    let pois : ℕ → ℝ := fun j => Real.exp (-U) * U ^ j / (j.factorial : ℝ)
    let loadStep : ℕ → ℝ := fun k =>
      ∑ j ∈ Finset.range (k + 1), w j * p j / (∑' i, w i * p i) * pois (k - j)
    (∀ k, loadStep k = p k) →
    ∑' i, w i * p i = w m * Real.exp (-U)

/-- **Kondrashov's sexual equilibrium under truncation selection.**

Let $U$ and $\nu$ be real numbers and $k_c$ a natural number, and write
$\pi_j(\nu) = e^{-\nu} \nu^j / j!$ for the Poisson weights with mean $\nu$. The number $\nu$ is
a sexual equilibrium for mutation rate $U$ and truncation threshold $k_c$ when $\nu > 0$ and
$$\nu = \frac{\sum_{j < k_c} j \, \pi_j(\nu)}{\sum_{j < k_c} \pi_j(\nu)} + U,$$
where the quotient is read as $0$ when $k_c = 0$. This is the fixed-point condition of the
following model: zygote loads are Poisson with mean $\nu$, the zygotes with fewer than $k_c$
mutations survive, and their offspring inherit a Poisson load whose mean is the mean load of
the survivors, then receive Poisson new mutations with mean $U$.

Source: derived here. The condition encodes the Poisson approximation, for free
recombination, of the truncation-selection model credited to A. S. Kondrashov, *Deleterious
mutations and the evolution of sexual reproduction*, Nature 336 (1988), 435–440
(not read; unverified); agreement with that source has not been checked. -/
def IsKondrashovSexualEquilibrium (U : ℝ) (kc : ℕ) (ν : ℝ) : Prop :=
  let pois : ℕ → ℝ := fun j => Real.exp (-ν) * ν ^ j / (j.factorial : ℝ)
  0 < ν ∧
    ν = (∑ j ∈ Finset.range kc, (j : ℝ) * pois j) / (∑ j ∈ Finset.range kc, pois j) + U

/-- **Kondrashov's deterministic mutation theorem, as a statement to prove.**

Let $U > 0$ be the genomic deleterious mutation rate and write
$\pi_j(\nu) = e^{-\nu} \nu^j / j!$. For a natural number $k_c$, the truncation threshold, call
a real number $\nu$ a sexual equilibrium for $k_c$ when $\nu > 0$ and
$$\nu = \frac{\sum_{j < k_c} j \, \pi_j(\nu)}{\sum_{j < k_c} \pi_j(\nu)} + U,$$
and put $\bar w_{\mathrm{sex}}(k_c, \nu) = \sum_{j < k_c} \pi_j(\nu)$, the sexual mean fitness,
which is the probability that a Poisson load with mean $\nu$ is below $k_c$. Then the
following four statements hold.

1. (Existence.) For every $k_c \ge 1$ there is a sexual equilibrium for $k_c$.
2. (Mean fitness at equilibrium.) For every $k_c \ge 1$ and every sexual equilibrium $\nu$ for
   $k_c$, $\bar w_{\mathrm{sex}}(k_c, \nu) < 1$ and
   $\bar w_{\mathrm{sex}}(k_c, \nu) = \nu \, \pi_{k_c - 1}(\nu) / U$.
3. (Large thresholds.) For every sequence $(\nu_{k_c})$ such that $\nu_{k_c}$ is a sexual
   equilibrium for $k_c$ for every $k_c \ge 1$, $\bar w_{\mathrm{sex}}(k_c, \nu_{k_c}) \to 1$
   as $k_c \to \infty$; if moreover $U > \log 2$, then
   $\bar w_{\mathrm{sex}}(k_c, \nu_{k_c}) > 2 e^{-U}$ for all sufficiently large $k_c$.
4. (Small mutation rates.) If $U \le \log 2$, then $\bar w_{\mathrm{sex}}(k_c, \nu) < 2 e^{-U}$
   for every $k_c \ge 1$ and every sexual equilibrium $\nu$ for $k_c$.

Source: credited to A. S. Kondrashov, *Deleterious mutations and the evolution of sexual
reproduction*, Nature 336 (1988), 435–440 (not read; unverified). The comparison with
$2 e^{-U}$, twice the asexual equilibrium mean fitness when the least-loaded class has fitness
$1$, is credited to that work as its test of whether sex overcomes its two-fold cost; that
reading, which of statements 1 to 4 the work contains, and under which hypotheses, have not
been checked, and the exact form above is this file's formulation. -/
theorem_wanted kondrashov_deterministic_mutation_threshold (U : ℝ) (hU : 0 < U) :
    let pois : ℝ → ℕ → ℝ := fun ν j => Real.exp (-ν) * ν ^ j / (j.factorial : ℝ)
    let wsex : ℕ → ℝ → ℝ := fun kc ν => ∑ j ∈ Finset.range kc, pois ν j
    (∀ kc : ℕ, 1 ≤ kc → ∃ ν, IsKondrashovSexualEquilibrium U kc ν) ∧
    (∀ kc : ℕ, 1 ≤ kc → ∀ ν, IsKondrashovSexualEquilibrium U kc ν →
      wsex kc ν < 1 ∧
      wsex kc ν = ν * pois ν (kc - 1) / U) ∧
    (∀ ν : ℕ → ℝ, (∀ kc, 1 ≤ kc → IsKondrashovSexualEquilibrium U kc (ν kc)) →
      Tendsto (fun kc => wsex kc (ν kc)) atTop (𝓝 1) ∧
      (Real.log 2 < U →
        ∀ᶠ kc in atTop, 2 * Real.exp (-U) < wsex kc (ν kc))) ∧
    (U ≤ Real.log 2 → ∀ kc : ℕ, 1 ≤ kc → ∀ ν, IsKondrashovSexualEquilibrium U kc ν →
      wsex kc ν < 2 * Real.exp (-U))

end WantedExt.Biology.MutationSelectionAdaptiveWalksWanted
