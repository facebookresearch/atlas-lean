# Series for the expected discounted transition cost

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$ with unique stationary probability $\pi$ positive on every state. Write $D=\operatorname{diag}(\pi)$. Fix a discount $0<\gamma<1$ and real transition costs $g$ of finite second moment under $\pi(i)P_{ij}$. Let $\bar g(i)=\sum_jP_{ij}g(i,j)$.

The expected discounted cost $J^*(i)$ is well defined and finite for every starting state $i$. The function $J^*$ belongs to $L^2(S,D)$ and has the representation

$$
J^*=\sum_{k=0}^{\infty}\gamma^k P^k\bar g.
$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)

## Proof depends on

- [A Markov transition is nonexpansive in the stationary norm](transition-nonexpansive-in-stationary-norm.md)
- [Chapman–Kolmogorov equations, forward (law) form](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §II, p. 676 (discounted cost), Assumption 1, p. 679 (chain and costs), and §V, Lemma 2, p. 680 (finiteness and series).
