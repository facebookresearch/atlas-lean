# Some computable interval map has a Π₁-complete attractor and a non-computable physical measure

There is a computable map of the unit interval whose attractor, a transitive metric and statistical attractor inside a Cantor set, is a $\Pi_1$-complete closed set, so that neither the attractor nor the unique physical measure it supports is computable.

Let $f\colon [0,1] \to [0,1]$ be a map and $\lambda$ Lebesgue measure. For $x \in [0,1]$ let $\omega(x)$ be its $\omega$-limit set, and for a closed set $A$ let $\rho(A) = \{x : \omega(x) \subseteq A\}$ be its topological basin.

- $A$ is a *metric attractor* if $\rho(A)$ has full measure and no strictly smaller closed set $A' \subset A$ has $\rho(A')$ of positive measure.
- $A$ is a *statistical (physical) attractor* if there is a unique invariant probability measure $\mu$ with $\operatorname{supp}\mu = A$ and $\mu = \lim_{n\to\infty} \frac{1}{n}\sum_{i<n} \delta_{f^i(x)}$ (weak-$*$ limit) for $\lambda$-almost every $x$; such a $\mu$ is called a *physical measure*.
- $A$ is *transitive* if some point of $A$ has a dense orbit in $A$.
- For a fixed effective enumeration $(B_i)$ of all open balls with rational centers and radii, where the center and the radius are computable from $i$, the *outer collection* of a compact $K$ is $\{i : \overline{B_i} \cap K = \emptyset\}$. $K$ is $\Pi_1$ if its outer collection is computably enumerable, and *$\Pi_1$-complete* if its closed-ball hit index set $\{i:\overline{B_i}\cap K\ne\emptyset\}$ is $\Pi_1$-complete under computable many-one reductions.
- $f$ is *computable* if a Turing machine with an oracle for $x$ outputs $f(x)$ to any requested precision.

**Theorem (Rojas–Sablik).** There exist a computable map $f\colon [0,1] \to [0,1]$ and an invariant set $\mathcal{A} \subset [0,1]$ such that $\mathcal{A}$ is $\Pi_1$-complete and $\mathcal{A}$ is a transitive metric and statistical attractor for $f$. In particular, $f$ has a unique physical measure, which is not computable (Corollary 1 of the source).

The same method gives a computable map $f\colon [0,1] \to [0,1]$ with a $\Pi_2$-complete metric attractor (Corollary 2), whose statistical attractor is then the single point $\{0\}$. These lower bounds are complemented by general upper bounds on the complexity of metric, topological and statistical attractors of computable maps (Theorem 1).

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [The binary set defined by halting-forbidden words](halting-forbidden-binary-set.md)
- [A prefix cylinder tests nonhalting](nonhalting-prefix-cylinder-test.md)
- [The bounded-halting shift map](bounded-halting-shift-map.md)
- [The bounded-halting shift map is computable](bounded-halting-shift-rule.md)

## Expansion

For the dynamical construction choose an effective enumeration of all machines with $M_0$ nonhalting on empty input. Theorem 2 starts with the halting-forbidden binary set $A$, the prefix-cylinder test for nonhalting, and the computable bounded-halting shift map $T$. The remaining complexity argument establishes the $\Pi_1$ upper bound and uses the test to reduce the complement of the empty-input halting set to the closed-ball hit index set. Here the test cylinders are effectively separated from their complements: computing the compact set would let one decide the cylinder hits and hence nonhalting. This separation, not mere enumerability of the outer collection, gives noncomputability. The dynamical argument establishes that $A$ is closed and invariant, that $T$ on $A$ is a topologically mixing shift of positive entropy, and that $A$ is the intersection of the iterated images of the whole space, so it contains every orbit's $\omega$-limit set. It also establishes that $A$ is the topological and metric attractor and is the statistical attractor for every shift-ergodic reference probability measure of full support.

Theorem 6 starts with the nested interval construction of $\mathcal C\subseteq[0,1]$ and the binary coding map $\phi$. The interval steps include establishing $\lambda(\mathcal C)=1/2$, the computability of $\mathcal C$ as a closed subset of $[0,1]$, and the homeomorphism property and computability of $\phi$ in both directions. The coding must also identify the pushforward of fair Bernoulli measure with normalized Lebesgue measure on $\mathcal C$. The extension on complementary gaps gives a computable interval map $f$ that preserves $\mathcal C$ and is conjugate to $T$ there. The remaining proof shows that Lebesgue-almost every orbit accumulates only on $\mathcal C$ and that the coding transfers metric and statistical attractors to attractors of the same type.

Corollary 1 applies this embedding to the symbolic construction, identifies $\mathcal A=\phi(A)$, and establishes transitivity, $\Pi_1$-completeness, and noncomputability of the unique physical measure.

## Sources

- C. Rojas and M. Sablik, "On the algorithmic descriptive complexity of attractors in topological dynamics", Ergodic Theory and Dynamical Systems 45 (2025), no. 8, 2533–2560, https://doi.org/10.1017/etds.2024.135; read in arXiv:2311.15234v2 (Definitions 1 to 5, Theorems 1, 2 and 6 and Corollaries 1 and 2 of arXiv:2311.15234v2).
