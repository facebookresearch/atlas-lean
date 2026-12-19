# A Markov transition is nonexpansive in the stationary norm

Let $P$ be the transition matrix of an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$. Here irreducibility means that each state can reach every other state, and aperiodicity means that for each $i$ the set of integers $n\ge 1$ with $(P^n)_{ii}>0$ has greatest common divisor one. Suppose its unique stationary probability $\pi$ satisfies $\pi(i)>0$ for each $i\in S$. Write $D=\operatorname{diag}(\pi)$.

For every $J:S\to\mathbb R$ with $\|J\|_D^2=\sum_i\pi(i)J(i)^2<\infty$, the function $(PJ)(i)=\sum_jP_{ij}J(j)$ satisfies

$$
\|PJ\|_D\le\|J\|_D.
$$

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)

## Proof depends on

- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §III-A, p. 677 (norm), Assumption 1, part 1, p. 679 (chain), and §V, Lemma 1, p. 680 (inequality).
