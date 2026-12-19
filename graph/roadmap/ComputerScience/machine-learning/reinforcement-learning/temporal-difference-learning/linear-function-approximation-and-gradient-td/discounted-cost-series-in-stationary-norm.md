# Series for the expected discounted transition cost

Let $(i_t)_{t\ge0}$ be an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$ with transition matrix $P$ and unique stationary probability $\pi$ positive on every state. Here irreducibility means that each state can reach every other state, and aperiodicity means that for each $i$ the set of integers $n\ge 1$ with $(P^n)_{ii}>0$ has greatest common divisor one. Write $D=\operatorname{diag}(\pi)$, $\|J\|_D=(\sum_{i\in S}\pi(i)J(i)^2)^{1/2}$ and $L^2(S,D)=\{J:S\to\mathbb R:\|J\|_D<\infty\}$. Fix a discount $0<\gamma<1$ and real transition costs $g$ of finite second moment under $\pi(i)P_{ij}$. Let $\bar g(i)=\sum_jP_{ij}g(i,j)$, write $\mathbb E_i$ for expectation along the chain started at $i$, and set

$$
J^*(i)=\mathbb E_i\left[\sum_{t=0}^{\infty}\gamma^t g(i_t,i_{t+1})\right].
$$

This expectation is well defined and finite for every starting state $i$. The function $J^*$ belongs to $L^2(S,D)$ and has the representation

$$
J^*=\sum_{k=0}^{\infty}\gamma^k P^k\bar g.
$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [A Markov transition is nonexpansive in the stationary norm](transition-nonexpansive-in-stationary-norm.md), giving $\|\gamma^kP^k\bar g\|_D\le\gamma^k\|\bar g\|_D$.
- [Chapman–Kolmogorov equations, forward (law) form](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/map-eq-bind-pow.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the stationary start: $\sum_i\pi(i)\mathbb E_i[\sum_t\gamma^t|g(i_t,i_{t+1})|]<\infty$, so each $J^*(i)$ is finite because $\pi(i)>0$.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for the series identity at each state.
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md), for the counting sum weighted by $\pi$: the partial sums converge to $J^*$ at every state, so $\|J^*\|_D\le\sum_k\gamma^k\|P^k\bar g\|_D\le\|\bar g\|_D/(1-\gamma)$, and the same bound on tails gives convergence of the partial sums in $\|\cdot\|_D$.

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §II, p. 676 (discounted cost), Assumption 1, p. 679 (chain and costs), and §V, Lemma 2, p. 680 (finiteness and series).
