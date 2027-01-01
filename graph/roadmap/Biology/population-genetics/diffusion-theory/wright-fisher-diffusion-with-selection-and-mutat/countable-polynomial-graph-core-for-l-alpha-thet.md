# A countable polynomial core for the Wright–Fisher generator with selection and mutation

Fix $\alpha \in \mathbb{R}$ and $\theta_1, \theta_2 \ge 0$, and let $\mathcal{L}_{\alpha, \theta}$ be [the generator of the Wright–Fisher diffusion with selection and mutation](selection-mutation-generator.md). The set

$$\mathcal{G} = \bigl\{(p, \mathcal{L}_{\alpha, \theta}\, p) : p \text{ a polynomial with rational coefficients}\bigr\}$$

is a countable set of pairs of bounded continuous functions on $[0, 1]$ whose bounded-pointwise closure contains the graph $\{(f, \mathcal{L}_{\alpha, \theta} f) : f \in C^2[0, 1]\}$. So it satisfies the hypothesis of [a countable bounded-pointwise graph core](../../../../Probability/markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md) for the Wright–Fisher martingale problem.

The proof: polynomials approximate $f$, $f'$ and $f''$ uniformly on $[0, 1]$, polynomials with rational coefficients approximate those in $C^2[0, 1]$, and $\mathcal{L}_{\alpha, \theta}$ is continuous from $C^2[0, 1]$ to $C[0, 1]$.

## Depends on

- [Countable bounded-pointwise graph core for martingale problems](../../../../Probability/markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md)
- [Generator of the Wright–Fisher diffusion with selection and mutation](selection-mutation-generator.md)
- [Bounded continuous functions](../../../../Topology/function-spaces/bounded-continuous-functions/bounded-continuous-functions.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Definition of countable types](../../../../SetTheory/sets-functions-relations/countable-types/definition-of-countable-types.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Uniform polynomial approximation on a closed interval](../../../../Analysis/approximation-theory/polynomial-approximation-and-interpolation/weierstrass-approximation-theorem/uniform-polynomial-approximation-on-a-closed-int.md)
- [Evaluating the formal derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Rational density in an Archimedean ordered field](../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)
- [The sup norm of a bounded continuous function](../../../../Topology/function-spaces/bounded-continuous-functions/the-sup-norm-of-a-bounded-continuous-function.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 4 (cores and martingale problems).
