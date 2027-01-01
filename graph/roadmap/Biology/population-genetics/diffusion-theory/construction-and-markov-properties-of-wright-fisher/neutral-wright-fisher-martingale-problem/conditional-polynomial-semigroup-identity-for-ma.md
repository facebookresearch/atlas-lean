# Conditional polynomial-semigroup identity for martingale-problem solutions with triangular generators

Let $E$ be $[0, 1]$ or a simplex, and let $A$ be a linear operator that maps the polynomials of degree at most $n$ into themselves for every $n$, such as the neutral Wright–Fisher generator, the Wright–Fisher generator with mutation, or the $K$-allele generator. Write $e^{tA}$ for the matrix exponential of $A$ on the finite-dimensional space of polynomials of degree at most $n$. If $X$ solves the [martingale problem](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $A$ on polynomials with respect to $(\mathcal F_t)$, with any initial law, then for every polynomial $p$ and all $s \le t$,

$$\mathbb E[p(X_t) \mid \mathcal F_s] = \bigl(e^{(t-s)A} p\bigr)(X_s) \quad \text{almost surely}.$$

Integrability is automatic since $E$ is compact. Proof sketch: for $F \in \mathcal F_s$, the vector $m(t) = \bigl(\mathbb E[\mathbf 1_F\, q(X_t)]\bigr)_q$, with $q$ running over a monomial basis of degree at most $n$, satisfies the closed linear equation $m' = A^{\top} m$ for $t \ge s$, from the martingale identity at fixed times, with $m(s) = \bigl(\mathbb E[\mathbf 1_F\, q(X_s)]\bigr)_q$; its unique solution gives $\mathbb E[\mathbf 1_F\, p(X_t)] = \mathbb E[\mathbf 1_F\, (e^{(t-s)A} p)(X_s)]$.

## Depends on

- [Martingale problems (generic definition)](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [For a bounded linear operator $A$ on a Banach space, the family $(e^{tA})_{t\in\mathbb{R}}$ is a one-parameter uniformly continuous group](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)
- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Backward generator of the Wright–Fisher diffusion with selection](../wright-fisher-diffusion/generator.md)
- [Wright–Fisher generator with two-way mutation](../../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)

## Proof depends on

- [Martingales indexed by a preordered set](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Moment closure for polynomial-preserving generators](../../../../../Probability/markov-chains/martingale-problems/polynomial-preserving-generators-and-moment-clos.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Derivative of an interval integral at the upper endpoint](../../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Duhamel's formula (variation of constants)](../../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)
- [Forward uniqueness of the Duhamel solution](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/duhamel-s-formula/forward-duhamel-eq-on.md)
- [Uniqueness of the conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)
- [Moment duality with Kingman's coalescent](../wright-fisher-diffusion/generator-pow.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4, Section 4 (duality) and the moment method, <https://doi.org/10.1002/9780470316658>
- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", *Theoretical Population Biology* 26(2):119–164, 1984, <http://www.columbia.edu/cu/simontavare/STpapers-pdf/T84a.pdf> (background)
