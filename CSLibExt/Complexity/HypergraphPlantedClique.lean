/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Sublists
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# The `k`-partite hypergraph planted clique conjecture

This file states part (4) of Brennan and Bresler's Conjecture 2.3: for `s ≥ 3` and
`k = o(√n)`, no polynomial-time algorithm solves `k`-HPC^s(n, k, 1/2), the problem of testing
an `s`-uniform Erdős–Rényi hypergraph on `n` vertices with hyperedge probability `1/2` against
the same hypergraph with a planted `k`-clique that has one uniformly random vertex in each part
of a known partition of the vertices into `k` parts of size `n / k`.

## Main definitions

* `binomialRandomHypergraph n s p`: the random `s`-uniform hypergraph on `Fin n` containing
  each `s`-element subset independently with probability `p`.
* `partiteCliqueVertices n k σ`: the vertex set `{i * (n / k) + σ i | i : Fin k}`, which takes
  one vertex in each of the `k` blocks of `n / k` consecutive vertices.
* `plantedPartiteClique n k s p`: `binomialRandomHypergraph n s p` with every `s`-element subset
  of `partiteCliqueVertices n k σ` added, for `σ` uniformly random.
* `encodeInstance n k s H`: the instance `(n, k, b)` given to an algorithm, `b` listing the
  hyperedge indicators of `H`.
* `runWithCoins A q a`: the output law of `A` on `a` with `q(ℓ)` fair coins, `ℓ` the encoded
  length of `a`.
* `SolvableInRandomizedPolyTime P₀ P₁`: some test that is polynomial-time computable on the
  bitstring encodings and reads polynomially many fair coins has Type I plus Type II error at
  most `1 - ε` for all large indices, for some `ε > 0`.
* `KPartiteHypergraphPlantedCliqueConjecture`: the conjecture.

## Conventions

* The partition is the one into the `k` blocks of `n / k` consecutive vertices; the instance
  records `n` and `k`, so the algorithm knows the partition. The source notes that, since the
  partition is revealed, any partition into `k` parts of equal size may be used.
* Parameters are sequences `n t`, `k t` indexed by `t`, with `n t → ∞` and `k t ∣ n t` for
  every `t`, so that the parts have size `n t / k t` at every index.
* Running time and the number of coins are measured in the length of the encoded instance,
  which records `n` and `k` in binary and has one indicator for each `s`-element subset of the
  `n` vertices. For fixed `s ≥ 1`, `n ≥ s` and `k ≤ n`, that length lies between `n.choose s`,
  which is at least `(n / s) ^ s`, and a polynomial in `n`, so a bound polynomial in it is
  polynomial in `n` and conversely.

## References

* M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
  Leakage", COLT (2020), read in arXiv:2005.08099v2: Section 2 and Conjecture 2.3, p. 12 (the
  problem and the conjecture), Section 3, p. 13, and Section 6.2, pp. 35–36 (solving a detection
  problem, randomized polynomial time).
-/

@[expose] public section

namespace Cslib.Complexity.HypergraphPlantedClique

open Filter Asymptotics MeasureTheory ProbabilityTheory
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-- **Binomial random $s$-uniform hypergraph.** For $n, s \in \mathbb{N}$ and $p \in [0, 1]$,
the law, as a probability mass function, of a random set $H$ of subsets of
$\{0, \dots, n - 1\}$ that contains each $s$-element subset independently with probability $p$
and no other subset.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 2, p. 12 (the hypothesis $H_0$ of
$k\text{-HPC}^s(n, k, 1/2)$, defined before Conjecture 2.3), which is the case $p = 1/2$. -/
noncomputable def binomialRandomHypergraph (n s : ℕ) (p : unitInterval) :
    PMF (Set (Finset (Fin n))) :=
  (setBernoulli {e : Finset (Fin n) | e.card = s} p).toPMF

/-- **Clique vertices with one vertex in each block.** For $n, k \in \mathbb{N}$, with
$m = \lfloor n / k \rfloor$ ($m = 0$ when $k = 0$), and
$\sigma : \{0, \dots, k - 1\} \to \{0, \dots, m - 1\}$, the set
$\{\, i m + \sigma(i) : 0 \le i < k \,\}$ of elements of $\{0, \dots, n - 1\}$.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 2, p. 12 (the $k$-partite clique,
with one vertex in each part of a known partition into $k$ parts of size $n / k$, defined
before Conjecture 2.3; the source notes there that any such partition may be used). -/
def partiteCliqueVertices (n k : ℕ) (σ : Fin k → Fin (n / k)) : Finset (Fin n) :=
  Finset.univ.image fun i => Fin.castLE (Nat.mul_div_le n k) (finProdFinEquiv (i, σ i))

/-- **Hypergraph with a planted $k$-partite clique.** For $n, k, s \in \mathbb{N}$ and
$p \in [0, 1]$, with $m = \lfloor n / k \rfloor$ ($m = 0$ when $k = 0$): if $m > 0$, draw
$\sigma : \{0, \dots, k - 1\} \to \{0, \dots, m - 1\}$ uniformly at random and, independently,
$H$ from the binomial random $s$-uniform hypergraph on $\{0, \dots, n - 1\}$ with hyperedge
probability $p$ (defined above), and output $H \cup \{\, e \subseteq S : |e| = s \,\}$, where
$S = \{\, i m + \sigma(i) : 0 \le i < k \,\}$ is the set of clique vertices of $\sigma$ defined
above. If $m = 0$, the law is that of the binomial random $s$-uniform hypergraph alone.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 2, p. 12 (the hypothesis $H_1$ of
$k\text{-HPC}^s(n, k, 1/2)$, defined before Conjecture 2.3), which is the case $p = 1/2$, and
Section 12.1, p. 86 (the clique vertex set drawn uniformly among the sets with one vertex in
each part). -/
noncomputable def plantedPartiteClique (n k s : ℕ) (p : unitInterval) :
    PMF (Set (Finset (Fin n))) :=
  if h : 0 < n / k then
    haveI : Nonempty (Fin (n / k)) := ⟨⟨0, h⟩⟩
    (uniformOn (Set.univ : Set (Fin k → Fin (n / k)))).toPMF.bind fun σ =>
      (binomialRandomHypergraph n s p).map fun H =>
        H ∪ ↑((partiteCliqueVertices n k σ).powersetCard s)
  else binomialRandomHypergraph n s p

open scoped Classical in
/-- **Encoded hypergraph instance.** For $n, k, s \in \mathbb{N}$ and a set $H$ of subsets of
$\{0, \dots, n - 1\}$, the triple $(n, k, b)$, where $b$ is the list of booleans with one entry
for each $s$-element subset $e$ of $\{0, \dots, n - 1\}$, the entry being true exactly when
$e \in H$. The subsets are listed as increasing sequences in decreasing lexicographic order:
for $n = 4$ and $s = 2$, the order is $\{2, 3\}, \{1, 3\}, \{1, 2\}, \{0, 3\}, \{0, 2\},
\{0, 1\}$.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 2, p. 12 (the problem
$k\text{-HPC}^s(n, k, 1/2)$, defined before Conjecture 2.3), which fixes no encoding of
instances. -/
noncomputable def encodeInstance (n k s : ℕ) (H : Set (Finset (Fin n))) :
    ℕ × ℕ × List Bool :=
  (n, k, (List.sublistsLen s (List.finRange n)).map fun l => decide (l.toFinset ∈ H))

/-- **Output law of a randomized algorithm.** For a type $\alpha$ with a bitstring encoding, a
function $A : \alpha \times \{0, 1\}^* \to \beta$, a polynomial $q$ with natural-number
coefficients and $a \in \alpha$, the law of $A(a, r)$, where $r$ is a uniformly random list of
$q(\ell)$ booleans and $\ell$ is the length of the bitstring encoding of $a$.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 6.2, pp. 35–36 (randomized
polynomial-time algorithms have access to polynomially many independent random bits). -/
noncomputable def runWithCoins {α β : Type} [BitstringEncoding α] (A : α × List Bool → β)
    (q : Polynomial ℕ) (a : α) : PMF β :=
  (uniformOn (Set.univ : Set (Fin (q.eval (bitEncode a).length) → Bool))).toPMF.map
    fun r => A (a, List.ofFn r)

/-- **Solving a sequence of detection problems in randomized polynomial time.** For a type
$\alpha$ with a bitstring encoding and probability mass functions $P_0(t)$ (null) and $P_1(t)$
(planted) on $\alpha$ for $t \in \mathbb{N}$: there are a function
$R : \alpha \times \{0, 1\}^* \to \{0, 1\}$ that is computable in polynomial time on the
bitstring encodings of its inputs and outputs, a polynomial $q$ with natural-number
coefficients and a real number $\varepsilon > 0$ such that, for all sufficiently large $t$,

$$\Pr_{a \sim P_0(t)}[R(a, r) = \mathrm{true}] + \Pr_{a \sim P_1(t)}[R(a, r) = \mathrm{false}]
\le 1 - \varepsilon,$$

where $r$ is a uniformly random list of $q(\ell)$ booleans, independent of $a$, and $\ell$ is the
length of the bitstring encoding of $a$, as in the output law of a randomized algorithm defined
above.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Section 3, p. 13 (solving a hypothesis
testing problem: Type I plus Type II error bounded away from $1$) and Section 6.2, pp. 35–36
(randomized polynomial time). -/
def SolvableInRandomizedPolyTime {α : Type} [BitstringEncoding α] (P₀ P₁ : ℕ → PMF α) : Prop :=
  ∃ (R : α × List Bool → Bool) (q : Polynomial ℕ), IsPolyTime R ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ t in atTop, ((P₀ t).bind (runWithCoins R q) true).toReal +
      ((P₁ t).bind (runWithCoins R q) false).toReal ≤ 1 - ε

/-- **The $k$-partite hypergraph planted clique conjecture.** For every natural number
$s \ge 3$ and all sequences $n, k : \mathbb{N} \to \mathbb{N}$ with $n_t \to \infty$,
$k_t \mid n_t$ for every $t$ and $k_t = o(\sqrt{n_t})$ as $t \to \infty$, the following
sequence of detection problems is not solvable in randomized polynomial time, in the sense
defined above. At index $t$, the null law is that of the encoded instance $(n_t, k_t, b)$,
as defined above, of a hypergraph drawn from the binomial random $s$-uniform hypergraph on
$n_t$ vertices with hyperedge probability $1/2$, and the planted law is that of the encoded
instance of a hypergraph drawn from the same hypergraph with a planted $k_t$-clique that has
one uniformly random vertex in each of the $k_t$ blocks of $n_t / k_t$ consecutive vertices,
or the null law when $n_t = 0$.

Source: M. Brennan, G. Bresler, "Reducibility and Statistical-Computational Gaps from Secret
Leakage", COLT (2020), read in arXiv:2005.08099v2, Conjecture 2.3, part 4 (p. 12), with the
problem defined just before it in Section 2. -/
def KPartiteHypergraphPlantedCliqueConjecture : Prop :=
  ∀ s : ℕ, 3 ≤ s → ∀ n k : ℕ → ℕ, Tendsto n atTop atTop → (∀ t, k t ∣ n t) →
    (fun t => (k t : ℝ)) =o[atTop] (fun t => √(n t : ℝ)) →
    ¬ SolvableInRandomizedPolyTime
      (fun t => (binomialRandomHypergraph (n t) s ⟨1 / 2, by norm_num, by norm_num⟩).map
        (encodeInstance (n t) (k t) s))
      (fun t => (plantedPartiteClique (n t) (k t) s ⟨1 / 2, by norm_num, by norm_num⟩).map
        (encodeInstance (n t) (k t) s))

end Cslib.Complexity.HypergraphPlantedClique
