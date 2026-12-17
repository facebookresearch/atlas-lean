/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Fitness and RNA sequence landscapes

This file states, as results to prove, seven facts about fitness landscapes on spaces of
sequences, each in the form in which a work cited in its docstring states it.

1. **Neutral network threshold.** Keep each word of length $n$ over an alphabet of $\kappa \ge 2$
   letters independently with probability $p$, and set
   $\lambda^* = 1 - \kappa^{-1/(\kappa - 1)}$. If $p > \lambda^*$, the probability that the kept
   set is dense and induces a connected subgraph of the generalized Hamming graph tends to $1$
   as $n \to \infty$. If $p < \lambda^*$, the probability that it induces a connected subgraph
   and the probability that it is dense both tend to $0$.
2. **NK landscapes.** When the fitness table entries are independent and identically
   distributed, the mean, over the ordered pairs of genotypes at Hamming distance $d$, of the
   covariance of their fitnesses divided by the variance of the first is
   $\prod_{j=0}^{d-1} (1 - (K + 1)/(N - j))$. For $K = 0$ there is almost surely a unique strict
   local maximum, and it is the global maximum. For $K = N - 1$ the expected number of strict
   local maxima is $2^N/(N + 1)$.
3. **Elementary landscapes.** On a finite graph whose vertices all have degree $D > 0$, a
   nonconstant landscape $f$ with mean $\bar f$ satisfies $\Delta f = \lambda (f - \bar f)$ for
   the graph Laplacian $\Delta$ if and only if its random-walk autocorrelation is
   $(1 - \lambda/D)^s$. On a connected regular graph every landscape is its mean plus pairwise
   orthogonal eigenvectors of $\Delta$ with positive eigenvalues, and the squared norms of these
   components give the random-walk autocorrelation. The Laplacian of the generalized Hamming
   graph has the eigenvalues $\kappa p$ for $0 \le p \le n$, with multiplicities
   $\binom{n}{p} (\kappa - 1)^p$, and no others.

The threshold in item 1 is motivated by the neutral networks of secondary structures of RNA, the
sets of sequences that fold into a common structure (Reidys, Stadler and Schuster 1997). Each
declaration docstring names the copy of each work that was read and the locators used there. A
work marked (not read; unverified) was not read, and is credited only as a work that was read
cites it.

## References

* C. Reidys, P. F. Stadler and P. Schuster, *Generic properties of combinatory maps: neutral
  networks of RNA secondary structures*, Bulletin of Mathematical Biology 59 (1997), 339–397
  (read in the authors' preprint, Santa Fe Institute working paper 95-07-058).
* C. M. Reidys, *Random induced subgraphs of generalized $n$-cubes*, Advances in Applied
  Mathematics 19 (1997), 360–377 (not read; unverified).
* C. M. Reidys and P. F. Stadler, *Combinatorial landscapes*, SIAM Review 44 (2002), 3–54 (read
  in the authors' preprint, Los Alamos report LA-UR 00-6033).
* S. A. Kauffman and E. D. Weinberger, *The NK model of rugged fitness landscapes and its
  application to maturation of the immune response*, Journal of Theoretical Biology 141
  (1989), 211–245.
* S. A. Kauffman and S. Levin, *Towards a general theory of adaptive walks on rugged
  landscapes*, Journal of Theoretical Biology 128 (1987), 11–45 (not read; unverified).
* E. D. Weinberger, *Correlated and uncorrelated fitness landscapes and how to tell the
  difference*, Biological Cybernetics 63 (1990), 325–336 (not read; unverified).
* E. D. Weinberger, *Local properties of Kauffman's N-k model: a tunably rugged energy
  landscape*, Physical Review A 44 (1991), 6399–6413 (not read; unverified).
* P. R. A. Campos, C. Adami and C. O. Wilke, *Optimal adaptive performance and delocalization in
  NK fitness landscapes*, Physica A 304 (2002), 495–506 (read as arXiv:physics/0109020v1).
* L. Altenberg, *NK fitness landscapes*, Section B2.7.2 of T. Bäck, D. B. Fogel and
  Z. Michalewicz (eds.), *Handbook of Evolutionary Computation*, Institute of Physics Publishing
  and Oxford University Press, 1997 (read in the author's online copy dated 27 November 1996,
  with a note added in 2013).
* L. K. Grover, *Local search and the local structure of NP-complete problems*, Operations
  Research Letters 12 (1992), 235–243 (not read; unverified).
* P. F. Stadler, *Landscapes and their correlation functions*, Journal of Mathematical
  Chemistry 20 (1996), 1–45 (not read; unverified).
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2012 (read in the
  authors' preprint PDF).
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.FitnessRnaSequenceLandscapesWanted

/-! ## Neutral networks in generalized Hamming graphs -/

/-- **Dense vertex sets.** A finite set $S$ of vertices of a simple graph $G$ is dense in $G$
when every vertex of $G$ lies in $S$ or is adjacent to a vertex of $S$.

Source: C. Reidys, P. F. Stadler and P. Schuster, Generic properties of combinatory maps: neutral
networks of RNA secondary structures, Bulletin of Mathematical Biology 59 (1997), 339–397,
Definition 4, with the closure of a vertex set from Section 3.1.1 (both numbered as in the
authors' preprint, Santa Fe Institute working paper 95-07-058). There a subgraph is dense when
the closure of its vertex set, that is, the set together with every vertex at distance $1$ from
it, is the whole vertex set. -/
def IsDenseIn {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

open Classical in
/-- **Reidys–Stadler–Schuster neutral network threshold, as a statement to prove.**

The density and connectivity thresholds for random induced subgraphs of generalized Hamming
graphs, as C. Reidys, P. F. Stadler and P. Schuster state them in Theorems 1 and 2 (see Source
below), in the form to prove here.

Fix a natural number $\kappa \ge 2$ and a real number $p$ with $0 < p < 1$. For each natural
number $n$, let $Q_\kappa^n$ be the generalized Hamming graph: its vertices are the $\kappa^n$
words of length $n$ over an alphabet of $\kappa$ letters, and two words are adjacent when they
differ in exactly one position. Let $S$ be a random set of vertices of $Q_\kappa^n$ that contains
each vertex independently with probability $p$, so that the probability that $S$ has a given
property is the sum of $p^{|A|} (1 - p)^{\kappa^n - |A|}$ over the vertex sets $A$ with that
property. Call $S$ dense when every vertex lies in $S$ or is adjacent to a vertex of $S$, let
$\Gamma_n$ be the subgraph of $Q_\kappa^n$ induced on $S$ (the graph with no vertices counts as
not connected), and set
$$\lambda^* = 1 - \kappa^{-1/(\kappa - 1)}.$$

1. If $\lambda^* < p$, the probability that $S$ is dense and $\Gamma_n$ is connected tends to
   $1$ as $n \to \infty$.
2. If $p < \lambda^*$, the probability that $\Gamma_n$ is connected tends to $0$ as
   $n \to \infty$, and so does the probability that $S$ is dense.

Source: C. Reidys, P. F. Stadler and P. Schuster, Generic properties of combinatory maps: neutral
networks of RNA secondary structures, Bulletin of Mathematical Biology 59 (1997), 339–397,
Section 3.1.2, Theorem 1 with the Remark after it, and Theorem 2 with (15) (numbered as in the
authors' preprint, Santa Fe Institute working paper 95-07-058). The model of Section 3.1.2 gives
each induced subgraph the probability above. Theorem 1, written out for generalized hypercubes
in the Remark after it, makes $\lambda^*$ the threshold for density: above it the probability
that the random subgraph is dense tends to $1$, below it to $0$. Theorem 2 makes the same
$\lambda^*$ the threshold for connectedness in generalized hypercubes, with the same two
limits. Clause 1 joins the two limits above the threshold, as Corollaries 6 and 7 of Section 4.2
do for products of two generalized hypercubes. C. M. Reidys and P. F. Stadler, Combinatorial
landscapes, SIAM Review 44 (2002), 3–54, Theorem 5.5 (numbered as in the authors' preprint, Los
Alamos report LA-UR 00-6033), restates the connectivity threshold and credits it to C. M. Reidys,
Random induced subgraphs of generalized $n$-cubes, Advances in Applied Mathematics 19 (1997),
360–377, as cited in that theorem (not read; unverified). -/
theorem_wanted neutral_network_connectivity_threshold
    (κ : ℕ) (hκ : 2 ≤ κ) (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    let Q : (n : ℕ) → SimpleGraph (Fin n → Fin κ) := fun n =>
      SimpleGraph.fromRel fun x y => hammingDist x y = 1
    let prob : (n : ℕ) → (Finset (Fin n → Fin κ) → Prop) → ℝ := fun n P =>
      ∑ S : Finset (Fin n → Fin κ),
        if P S then p ^ S.card * (1 - p) ^ (Fintype.card (Fin n → Fin κ) - S.card) else 0
    let critical : ℝ := 1 - (κ : ℝ) ^ (-(1 / ((κ : ℝ) - 1)))
    (critical < p →
      Tendsto (fun n : ℕ => prob n fun S : Finset (Fin n → Fin κ) =>
          IsDenseIn (Q n) S ∧ ((Q n).induce (S : Set (Fin n → Fin κ))).Connected)
        atTop (𝓝 1)) ∧
    (p < critical →
      Tendsto (fun n : ℕ => prob n fun S : Finset (Fin n → Fin κ) =>
          ((Q n).induce (S : Set (Fin n → Fin κ))).Connected)
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => prob n fun S : Finset (Fin n → Fin κ) => IsDenseIn (Q n) S)
        atTop (𝓝 0))

/-! ## NK fitness landscapes -/

/-- **Strict local maxima on the binary hypercube.** Let $F$ be a real-valued function on the
words of length $N$ over a two-letter alphabet. A word $x$ is a strict local maximum of $F$ when
$F(y) < F(x)$ for every word $y$ at Hamming distance $1$ from $x$, that is, for every word $y$
that differs from $x$ in exactly one position.

Source: S. A. Kauffman and E. D. Weinberger, The NK model of rugged fitness landscapes and its
application to maturation of the immune response, Journal of Theoretical Biology 141 (1989),
211–245, p. 215, where a local optimum is a sequence whose fitness exceeds that of every
sequence one mutation away; for binary sequences of length $N$ these are the $N$ sequences
obtained by switching one letter (p. 218). -/
def IsHypercubeLocalMax {N : ℕ} (F : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : Prop :=
  ∀ y, hammingDist x y = 1 → F y < F x

/-- **Fitness correlation in NK landscapes, as a statement to prove.**

The correlation formula for NK landscapes that L. Altenberg's note of 2013 attributes to
P. R. A. Campos, C. Adami and C. O. Wilke (see Source below), in the form to prove here.

Let $N \ge 1$ and $K$ be natural numbers. A genotype is a word $x = (x_1, \dots, x_N)$ over a
two-letter alphabet, and every locus $i$ reads a set $V_i$ of exactly $K + 1$ loci. For each
locus $i$ and each assignment $u$ of letters to the loci of $V_i$, let $f_{i,u}$ be a real
random variable on a probability space. Assume that the whole family $(f_{i,u})$ is
independent, that all its members have the same distribution, and that each has finite positive
variance. The fitness of a genotype $x$ is the random variable
$$F(x) = \frac{1}{N} \sum_{i=1}^{N} f_{i,\, x|_{V_i}},$$
where $x|_{V_i}$ is the restriction of $x$ to the loci of $V_i$. Then, for every $d \le N$, the
mean of the ratio $\operatorname{Cov}(F(x), F(y)) / \operatorname{Var}(F(x))$ over the
$2^N \binom{N}{d}$ ordered pairs $(x, y)$ of genotypes at Hamming distance $d$ is
$$\prod_{j=0}^{d-1} \left(1 - \frac{K + 1}{N - j}\right).$$

Source: P. R. A. Campos, C. Adami and C. O. Wilke, Optimal adaptive performance and
delocalization in NK fitness landscapes, Physica A 304 (2002), 495–506, Appendix A with (A.1)
(numbered as in arXiv:physics/0109020v1). That appendix obtains the correlation at Hamming
distance $d$ as the chance that the contribution of one locus is left unchanged when $d$
distinct loci mutate, a ratio of falling factorials, and adds that the result is the same
however the interacting loci are chosen. In the derivation of (A.1) a single mutation leaves a
contribution unchanged at $N - K$ of the $N$ loci; with $K + 1$ loci read per contribution, as
here, that count is $N - K - 1$, which gives the product above. L. Altenberg, NK fitness
landscapes, Section B2.7.2 of T. Bäck, D. B. Fogel and Z. Michalewicz (eds.), Handbook of
Evolutionary Computation, Institute of Physics Publishing and Oxford University Press, 1997,
p. 5, note 1 (in the author's online copy dated 27 November 1996, where that note was added in
2013), credits to Campos, Adami and Wilke a factorial formula for this correlation, valid for
every choice of neighborhoods and written for contributions that read $K + 1$ loci; it equals
the product above. Both works take entries uniformly distributed on an interval and speak of the
correlation at distance $d$; the form to prove here takes any independent, identically
distributed entries of finite positive variance, and reads that correlation as the mean over
ordered pairs above. -/
theorem_wanted nk_landscape_autocorrelation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N K : ℕ) (hN : 0 < N) (nbhd : Fin N → Finset (Fin N))
    (hcard : ∀ i, (nbhd i).card = K + 1)
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hind : iIndepFun f μ)
    (hident : ∀ a b, IdentDistrib (f a) (f b) μ μ) (hvar : ∀ a, 0 < variance (f a) μ) :
    let F : (Fin N → Bool) → Ω → ℝ := fun x ω => (∑ i, f ⟨i, fun j => x j.1⟩ ω) / N
    ∀ d ≤ N,
      (∑ x, ∑ y ∈ Finset.univ.filter (fun y => hammingDist x y = d),
          covariance (F x) (F y) μ / variance (F x) μ) / ((2 : ℝ) ^ N * N.choose d) =
        ∏ j ∈ Finset.range d, (1 - ((K : ℝ) + 1) / ((N : ℝ) - j))

/-- **Additive NK landscapes have a single peak, as a statement to prove.**

The single peak of NK landscapes with $K = 0$, as S. A. Kauffman and E. D. Weinberger describe
it on pp. 218–219 (see Source below), in the form to prove here.

Let $N$ be a natural number and let every locus $i$ read only itself, which is the case $K = 0$
of an NK landscape. For each locus $i$ and each letter $u$ of a two-letter alphabet, viewed as
an assignment of a letter to the single locus $i$, let $f_{i,u}$ be a measurable real random
variable on a probability space $(\Omega, \mu)$. Assume that the whole family $(f_{i,u})$ is
independent and that no $f_{i,u}$ has an atom: $\mu(f_{i,u} = c) = 0$ for every real number
$c$. The fitness of a word $x = (x_1, \dots, x_N)$ over the alphabet is
$$F(x) = \frac{1}{N} \sum_{i=1}^{N} f_{i,\, x_i},$$
and a word $z$ is a strict local maximum of $F$ when $F(y) < F(z)$ for every word $y$ that
differs from $z$ in exactly one position. Then almost surely there is a word $x$ with
$F(y) < F(x)$ for every word $y \ne x$, and every strict local maximum of $F$ equals $x$.

Source: S. A. Kauffman and E. D. Weinberger, The NK model of rugged fitness landscapes and its
application to maturation of the immune response, Journal of Theoretical Biology 141 (1989),
211–245, pp. 217–219. There the fitness of a sequence is the mean of the contributions of its loci,
(1) on p. 217, and each contribution is drawn independently from the uniform distribution on
$(0, 1)$. For $K = 0$, setting ties aside, at each locus one of the two letters gives the larger
contribution; the sequence of these letters is the one global optimum, and from any other sequence
fitter one-mutant neighbors lead step by step to it, so no other sequence is a local optimum.
L. Altenberg, NK fitness landscapes, Section B2.7.2 of T. Bäck, D. B. Fogel and Z. Michalewicz
(eds.), Handbook of Evolutionary Computation, Institute of Physics Publishing and Oxford University
Press, 1997, p. 4 (in the author's online copy dated 27 November 1996), records for $K = 0$ one
genotype that every adaptive walk reaches, in a synopsis, begun on p. 3, of results from three
works, one of them E. D. Weinberger, Local properties of Kauffman's N-k model: a tunably rugged
energy landscape, Physical Review A 44 (1991), 6399–6413, as cited in that synopsis
(not read; unverified). The form to prove here allows any independent contributions without atoms,
for which ties have probability $0$, and is stated almost surely. -/
theorem_wanted nk_landscape_additive_unique_optimum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (nbhd : Fin N → Finset (Fin N)) (hnbhd : ∀ i, nbhd i = {i})
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hmeas : ∀ a, Measurable (f a))
    (hind : iIndepFun f μ) (hatom : ∀ a (c : ℝ), μ {ω | f a ω = c} = 0) :
    let F : (Fin N → Bool) → Ω → ℝ := fun x ω => (∑ i, f ⟨i, fun j => x j.1⟩ ω) / N
    ∀ᵐ ω ∂μ, ∃ x : Fin N → Bool,
      (∀ y, y ≠ x → F y ω < F x ω) ∧ ∀ z, IsHypercubeLocalMax (fun y => F y ω) z → z = x

/-- **Kauffman–Levin count of local maxima, as a statement to prove.**

The mean count of local maxima of NK landscapes with $K = N - 1$, as S. A. Kauffman and
E. D. Weinberger report it on p. 219 (see Source below), in the form to prove here.

Let $N$ be a natural number and let every locus read all $N$ loci, which is the case $K = N - 1$
of an NK landscape: the fitness table of locus $i$ has an entry $f_{i,u}$ for every word $u$ of
length $N$ over a two-letter alphabet. Assume that the entries $f_{i,u}$ are independent,
identically distributed real random variables on a probability space $(\Omega, \mu)$, and that
none of them has an atom: $\mu(f_{i,u} = c) = 0$ for every real number $c$. The fitness of a
word $x$ is
$$F(x) = \frac{1}{N} \sum_{i=1}^{N} f_{i,\, x},$$
and a word $x$ is a strict local maximum of $F$ when $F(y) < F(x)$ for every word $y$ that
differs from $x$ in exactly one position. Then the expected number of strict local maxima of
$F$ is $2^N / (N + 1)$.

Source: S. A. Kauffman and E. D. Weinberger, The NK model of rugged fitness landscapes and its
application to maturation of the immune response, Journal of Theoretical Biology 141 (1989),
211–245, p. 219. For $K = N - 1$ a change at any locus redraws every contribution, so
the fitness of a sequence says nothing about those of its one-mutant neighbors, and such fully
random landscapes have $2^N / (N + 1)$ local optima on average, a value they credit to
S. A. Kauffman and S. Levin, Towards a general theory of adaptive walks on rugged landscapes,
Journal of Theoretical Biology 128 (1987), 11–45, as cited on that page (not read; unverified),
and to two other works. Their contributions are drawn independently from the uniform
distribution on $(0, 1)$ (p. 217). L. Altenberg, NK fitness landscapes, Section B2.7.2 of
T. Bäck, D. B. Fogel and Z. Michalewicz (eds.), Handbook of Evolutionary Computation, Institute
of Physics Publishing and Oxford University Press, 1997, p. 4 (in the author's online copy
dated 27 November 1996), gives for $K = N - 1$ the chance $1/(N + 1)$ that a given genotype beats
all its one-mutant neighbors, and $2^N / (N + 1)$ as the mean count of local optima. The form to
prove here allows any independent, identically distributed entries without atoms. -/
theorem_wanted nk_landscape_house_of_cards_local_maxima
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (nbhd : Fin N → Finset (Fin N)) (hnbhd : ∀ i, nbhd i = Finset.univ)
    (f : (Σ i : Fin N, nbhd i → Bool) → Ω → ℝ) (hind : iIndepFun f μ)
    (hident : ∀ a b, IdentDistrib (f a) (f b) μ μ)
    (hatom : ∀ a (c : ℝ), μ {ω | f a ω = c} = 0) :
    let F : (Fin N → Bool) → Ω → ℝ := fun x ω => (∑ i, f ⟨i, fun j => x j.1⟩ ω) / N
    ∫ ω, (Nat.card {x // IsHypercubeLocalMax (fun y => F y ω) x} : ℝ) ∂μ =
      (2 : ℝ) ^ N / (N + 1)

/-! ## Elementary landscapes and the graph Laplacian -/

/-- **Elementary landscapes.** Let $G$ be a simple graph on a finite vertex set $V$ with
Laplacian $\Delta$, the degree matrix minus the adjacency matrix. Let $f$ be a real-valued
function on $V$ with mean $\bar f = \frac{1}{|V|} \sum_{x \in V} f(x)$, and let $\lambda$ be a
real number. Then $f$ is elementary with eigenvalue $\lambda$ when
$$\Delta f = \lambda \, (f - \bar f),$$
where $\bar f$ on the right stands for the constant function with that value.

Source: C. M. Reidys and P. F. Stadler, Combinatorial landscapes, SIAM Review 44 (2002), 3–54,
Sections 3.1.1, 3.1.3 and 3.1.5 with (3.5) (numbered as in the authors' preprint, Los Alamos
report LA-UR 00-6033). There the graph Laplacian is the degree matrix minus the adjacency matrix,
the coefficient of the constant eigenfunction is the mean $\bar f$, and $f$ is called elementary
when $f - \bar f$ is an eigenfunction of the Laplacian with a positive eigenvalue. Read alone,
the equation above also holds for a constant $f$ with every $\lambda$, and on a disconnected
graph for some nonconstant $f$ with $\lambda = 0$; that definition leaves these cases out.
Section 3.1.5 credits the observation behind the notion to several works, among them
L. K. Grover, Local search and the local structure of NP-complete problems, Operations Research
Letters 12 (1992), 235–243, and P. F. Stadler, Landscapes and their correlation functions,
Journal of Mathematical Chemistry 20 (1996), 1–45, both as cited in that section
(not read; unverified). -/
def IsElementaryLandscape {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) (eig : ℝ) : Prop :=
  (G.lapMatrix ℝ).mulVec f = eig • (f - fun _ => (∑ x, f x) / Fintype.card V)

/-- **Stadler's characterization of elementary landscapes, as a statement to prove.**

The characterization of elementary landscapes by their random-walk autocorrelation, as
C. M. Reidys and P. F. Stadler state it in Section 4.1 (see Source below), in the form to prove
here.

Let $G$ be a simple graph on a finite vertex set in which every vertex has exactly $D$
neighbors, where $D > 0$. Let $A$ be its adjacency matrix and $\Delta$ its Laplacian, the
degree matrix minus $A$. Let $f$ be a real-valued function on the vertices that is not
constant, let $\bar f$ be its mean over the vertices, let $\lambda$ be a real number, and write
$g = f - \bar f$. For each natural number $s$ the random-walk autocorrelation of $f$ is
$$r(s) = \frac{g \cdot A^s g}{D^s \, (g \cdot g)},$$
where $\cdot$ is the standard inner product of real-valued functions on the vertices. Then
$\Delta f = \lambda (f - \bar f)$ holds if and only if $r(s) = (1 - \lambda / D)^s$ for every
natural number $s$.

Source: C. M. Reidys and P. F. Stadler, Combinatorial landscapes, SIAM Review 44 (2002), 3–54,
Section 2.2.1 with (2.4) and (2.5), and Section 4.1 with (4.2) and (4.3) (numbered as in the
authors' preprint, Los Alamos report LA-UR 00-6033). There $r(s)$ is the autocorrelation of $f$
along a random walk whose transition matrix $T$ is $A$ times the inverse of the degree matrix,
with the inner product weighted by the stationary distribution, which is uniform on a regular
graph; on a graph of degree $D$ this is the quotient above. Section 4.1 expands $r(s)$ over the
eigenvalues of $T$ and concludes that $f$ is elementary for $T$ exactly when $r(s)$ is the
$s$-th power of a single eigenvalue $\mu$ of $T$, and on regular graphs it writes
$\mu = 1 - \lambda / D$ for the corresponding Laplacian eigenvalue $\lambda$. It credits the
expansion to P. F. Stadler, Landscapes and their correlation functions, Journal of Mathematical
Chemistry 20 (1996), 1–45, as cited in that section (not read; unverified), and the random-walk
autocorrelation to E. D. Weinberger, Correlated and uncorrelated fitness landscapes and how to
tell the difference, Biological Cybernetics 63 (1990), 325–336, as cited in that section
(not read; unverified). The form to prove here allows any real $\lambda$ and does not assume
that $G$ is connected. -/
theorem_wanted elementary_landscape_iff_exponential_autocorrelation
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hD : 0 < D) (hreg : G.IsRegularOfDegree D) (f : V → ℝ) (hf : ∃ x y, f x ≠ f y)
    (eig : ℝ) :
    let fc : V → ℝ := f - (fun _ => (∑ x, f x) / Fintype.card V)
    let r : ℕ → ℝ := fun s => fc ⬝ᵥ (G.adjMatrix ℝ ^ s).mulVec fc / ((D : ℝ) ^ s * (fc ⬝ᵥ fc))
    IsElementaryLandscape G f eig ↔ ∀ s : ℕ, r s = (1 - eig / D) ^ s

/-- **Elementary decomposition and amplitude spectrum, as a statement to prove.**

The decomposition of a landscape into elementary components and the amplitude form of its
autocorrelation, as C. M. Reidys and P. F. Stadler state them in Sections 3.1, 3.3 and 4.1 (see
Source below), in the form to prove here.

Let $G$ be a connected simple graph on a finite vertex set in which every vertex has exactly
$D$ neighbors. Let $A$ be its adjacency matrix and $\Delta$ its Laplacian, the degree matrix
minus $A$. Let $f$ be a real-valued function on the vertices with mean $\bar f$, write
$h = f - \bar f$, and for each natural number $s$ let
$$r(s) = \frac{h \cdot A^s h}{D^s \, (h \cdot h)},$$
where $\cdot$ is the standard inner product of real-valued functions on the vertices and a
quotient with denominator $0$ is read as $0$. Then there are a finite set $\Lambda$ of real
numbers and, for each $\lambda \in \Lambda$, a real-valued function $g_\lambda$ on the vertices
such that:

1. every $\lambda \in \Lambda$ is positive, and $g_\lambda$ is a nonzero eigenvector of $\Delta$
   with eigenvalue $\lambda$;
2. $g_\lambda \cdot g_\nu = 0$ for distinct $\lambda, \nu \in \Lambda$;
3. $f = \bar f + \sum_{\lambda \in \Lambda} g_\lambda$;
4. for every natural number $s$,
   $$r(s) = \sum_{\lambda \in \Lambda} \frac{g_\lambda \cdot g_\lambda}{h \cdot h}
   \left(1 - \frac{\lambda}{D}\right)^s.$$

Source: C. M. Reidys and P. F. Stadler, Combinatorial landscapes, SIAM Review 44 (2002), 3–54,
Sections 3.1.1, 3.1.3, 3.3 and 4.1, with (3.4), (3.5), (3.20) and (4.3) (numbered as in the authors'
preprint, Los Alamos report LA-UR 00-6033). Section 3.1.1 notes that the Laplacian is symmetric and
nonnegative definite, that the constant functions are eigenvectors for $0$, and that, exactly when
the graph is connected, they are the only ones. Equation (3.4) expands $f$ in an orthonormal basis
of eigenvectors, the constant one carrying the mean, (3.5). Section 3.3 groups this expansion by
eigenspace, which writes $f$ as a superposition of elementary landscapes, and defines the amplitude
of an eigenvalue as the squared norm of the projection of $f - \bar f$ onto its eigenspace divided
by the squared norm of $f - \bar f$, (3.20); it credits the form of the amplitudes in Fourier
coefficients to P. F. Stadler, Landscapes and their correlation functions, Journal of Mathematical
Chemistry 20 (1996), 1–45, as cited in that section (not read; unverified). Equation (4.3) writes
$r(s)$ on a regular graph of degree $D$ as the sum, over the nonzero eigenvalues $\lambda$, of their
amplitudes times $(1 - \lambda / D)^s$. Here $g_\lambda$ is the projection of $f$ for $\lambda$, and
$\Lambda$ collects the eigenvalues whose projection is nonzero. Reading a quotient with denominator
$0$ as $0$, which covers a constant $f$, is part of the form to prove here. -/
theorem_wanted landscape_elementary_decomposition
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hreg : G.IsRegularOfDegree D) (hconn : G.Connected) (f : V → ℝ) :
    let fbar : V → ℝ := fun _ => (∑ x, f x) / Fintype.card V
    let fc : V → ℝ := f - fbar
    let r : ℕ → ℝ := fun s => fc ⬝ᵥ (G.adjMatrix ℝ ^ s).mulVec fc / ((D : ℝ) ^ s * (fc ⬝ᵥ fc))
    ∃ (Λ : Finset ℝ) (g : ℝ → V → ℝ),
      (∀ eig ∈ Λ, 0 < eig ∧ g eig ≠ 0 ∧ (G.lapMatrix ℝ).mulVec (g eig) = eig • g eig) ∧
      (∀ eig₁ ∈ Λ, ∀ eig₂ ∈ Λ, eig₁ ≠ eig₂ → g eig₁ ⬝ᵥ g eig₂ = 0) ∧
      f = fbar + (∑ eig ∈ Λ, g eig) ∧
      ∀ s : ℕ, r s = ∑ eig ∈ Λ, (g eig ⬝ᵥ g eig) / (fc ⬝ᵥ fc) * (1 - eig / D) ^ s

/-- **Laplacian spectrum of the generalized Hamming graph, as a statement to prove.**

The Laplacian spectrum of the generalized Hamming graph, from the adjacency spectrum that
A. E. Brouwer and W. H. Haemers give in Section 12.4.1 and the relation between the two spectra
of a regular graph that they give in Section 1.3.1 (see Source below), in the form to prove
here.

Let $\kappa \ge 1$ and $n$ be natural numbers, and let $Q_\kappa^n$ be the generalized Hamming
graph: its vertices are the words of length $n$ over an alphabet of $\kappa$ letters, and two
words are adjacent when they differ in exactly one position. Let $\Delta$ be its Laplacian, the
degree matrix minus the adjacency matrix, acting on real-valued functions on the vertices.
Then, for each natural number $p \le n$, the eigenspace of $\Delta$ for the eigenvalue
$\kappa p$ has dimension $\binom{n}{p} (\kappa - 1)^p$; and every real number $\lambda$ that
differs from $\kappa p$ for all natural numbers $p \le n$ has zero eigenspace, that is, it is
not an eigenvalue of $\Delta$.

Source: A. E. Brouwer and W. H. Haemers, Spectra of Graphs, Springer, New York, 2012,
Sections 1.1, 1.3, 1.3.1 and 12.4.1 (numbered as in the authors' preprint PDF). Section 12.4.1
gives the whole adjacency spectrum of the Hamming graph on the words of length $n$ over a
$\kappa$-letter alphabet: the eigenvalues $(\kappa - 1) n - \kappa p$ for $0 \le p \le n$,
with multiplicities $\binom{n}{p} (\kappa - 1)^p$. Section 1.3.1 writes the Laplacian of a graph
in which every vertex has $k$ neighbors as $k I - A$, so that its eigenvalues are $k$ minus
those of $A$; with $k = (\kappa - 1) n$ the list becomes $\kappa p$, with the same
multiplicities. Section 1.1 defines the Laplacian as the degree matrix minus the adjacency
matrix, and Section 1.3 notes that, these matrices being real and symmetric, the multiplicity of
an eigenvalue is the dimension of its eigenspace. C. M. Reidys and P. F. Stadler, Combinatorial
landscapes, SIAM Review 44 (2002), 3–54, Section 3.3 (numbered as in the authors' preprint, Los
Alamos report LA-UR 00-6033), likewise labels the $p$-th eigenspace of the Hamming graph over
$\alpha$ letters by the Laplacian eigenvalue $p \alpha$. -/
theorem_wanted hamming_graph_laplacian_eigenspaces (κ n : ℕ) (hκ : 0 < κ) :
    let L : Matrix (Fin n → Fin κ) (Fin n → Fin κ) ℝ :=
      (SimpleGraph.fromRel fun (x y : Fin n → Fin κ) => hammingDist x y = 1).lapMatrix ℝ
    (∀ p ≤ n, Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' L) ((κ : ℝ) * p)) =
        n.choose p * (κ - 1) ^ p) ∧
    ∀ eig : ℝ, (∀ p ≤ n, eig ≠ (κ : ℝ) * p) →
      Module.End.eigenspace (Matrix.toLin' L) eig = ⊥

end WantedExt.Biology.FitnessRnaSequenceLandscapesWanted
