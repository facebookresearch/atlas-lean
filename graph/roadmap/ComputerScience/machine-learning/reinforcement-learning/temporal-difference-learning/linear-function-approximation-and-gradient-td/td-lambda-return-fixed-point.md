# The discounted cost is the unique fixed point of the TD($\lambda$) return operator

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$ with unique stationary probability $\pi$ positive on every state. Write $D=\operatorname{diag}(\pi)$. Take real transition costs $g(i,j)$ of finite second moment under $\pi(i)P_{ij}$ and discount $0<\gamma<1$.

For each $\lambda\in[0,1]$, the equation for the TD($\lambda$) return operator

$$
T^{(\lambda)}J=J,\qquad J\in L^2(S,D),
$$

has exactly one solution, the expected discounted cost $J^*$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)

## Proof depends on

- [$L^p$ is complete for $1 \le p \le \infty$](../../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [Series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md)
- [Contraction of the TD($\lambda$) return operator](td-lambda-return-contraction.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Banach's fixed-point theorem: uniqueness](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-B, p. 677 (operator), Assumption 1, p. 679 (chain and costs), and §V, Lemma 5, p. 681 (fixed point and uniqueness).
