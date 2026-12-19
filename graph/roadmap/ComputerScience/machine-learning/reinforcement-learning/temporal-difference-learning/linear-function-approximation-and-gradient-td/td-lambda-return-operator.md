# Stationary norm and TD($\lambda$) return operator

Let $(i_t)_{t\ge 0}$ be an irreducible, aperiodic Markov chain on a nonempty finite or countably infinite set $S$, with transition probabilities $P_{ij}$. Here irreducibility means that each state can reach every other state, and aperiodicity means that for each $i$ the set of integers $n\ge 1$ with $(P^n)_{ii}>0$ has greatest common divisor one. Assume that it has a unique stationary probability $\pi$, that is, a unique probability on $S$ with $\sum_i\pi(i)P_{ij}=\pi(j)$ for all $j$, and that $\pi(i)>0$ for all $i$. Write $D=\operatorname{diag}(\pi)$ and use the stationary norm

$$
\|J\|_D=\left(\sum_{i\in S}\pi(i)J(i)^2\right)^{1/2},\qquad
L^2(S,D)=\{J:S\to\mathbb R:\|J\|_D<\infty\}.
$$

For discount $0<\gamma<1$ and transition costs $g:S\times S\to\mathbb R$ with $\sum_{i,j}\pi(i)P_{ij}g(i,j)^2<\infty$, set $\bar g(i)=\sum_j P_{ij}g(i,j)$. Write $\mathbb E_i$ for expectation starting at $i$ and denote the expected discounted cost by

$$
J^*(i)=\mathbb E_i\left[\sum_{t=0}^{\infty}\gamma^t g(i_t,i_{t+1})\right].
$$

For $J\in L^2(S,D)$ and $0\le\lambda<1$, the return operator averages the costs of the first $m+1$ transitions followed by a terminal estimate $J$. In matrix notation it is

$$
T^{(\lambda)}J=(1-\lambda)\sum_{m=0}^{\infty}\lambda^m
\left(\sum_{k=0}^{m}\gamma^k P^k\bar g+\gamma^{m+1}P^{m+1}J\right),
$$

where $(Pv)(i)=\sum_j P_{ij}v(j)$ and $P^0$ is the identity. At $\lambda=1$ define $T^{(1)}J=J^*$ for every $J$; each value $J^*(i)$ is finite and $J^*\in L^2(S,D)$ by the [series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md).

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Markov chain with respect to a filtration](../../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Series for the expected discounted transition cost](discounted-cost-series-in-stationary-norm.md)

## Proof depends on

None.

## Sources

- J. N. Tsitsiklis and B. Van Roy, [*An Analysis of Temporal-Difference Learning with Function Approximation*](https://www.mit.edu/~jnt/Papers/J063-97-bvr-td.pdf), IEEE Transactions on Automatic Control 42(5), 674-690 (1997), §II, pp. 675-676 (chain and cost), §III-A and B, p. 677 (norm and return operator), Assumption 1, p. 679 (stationarity and second moment), and §V, pp. 680-681 (notation before Lemma 2 and matrix form in Lemma 3).
