# Contraction of the TD($\lambda$) return operator

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$ with unique stationary probability $\pi$ positive on every state. Use $D=\operatorname{diag}(\pi)$ and the TD($\lambda$) return operator with discount $0<\gamma<1$ and real costs $g(i,j)$ of finite second moment under $\pi(i)P_{ij}$.

For each $\lambda\in[0,1]$, $T^{(\lambda)}$ maps $L^2(S,D)$ into itself. For all $J,H$ in this space,

$$
\|T^{(\lambda)}J-T^{(\lambda)}H\|_D
\le \frac{\gamma(1-\lambda)}{1-\gamma\lambda}\|J-H\|_D
\le \gamma\|J-H\|_D.
$$

The first contraction factor is zero at $\lambda=1$.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Stationary norm and TD($\lambda$) return operator](td-lambda-return-operator.md)
- [Contracting map](../../../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)

## Proof depends on

- [A Markov transition is nonexpansive in the stationary norm](transition-nonexpansive-in-stationary-norm.md)
- [Series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md), which gives $T^{(1)}J=J^*\in L^2(S,D)$ and the norm bound on the partial cost sums.
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md), for the counting sum weighted by $\pi$: for $\lambda<1$ the series defining $T^{(\lambda)}J$ converges at every state, and the norm bounds on its terms pass to the sum.

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-B, p. 677 (operator and endpoint), Assumption 1, p. 679 (chain and costs), and §V, Lemmas 3 and 4, p. 681 (self-map and contraction estimate).
