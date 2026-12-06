# Uniformly small row increments imply the conditional Lindeberg condition

For each $n$, let $X_{n,1},\ldots,X_{n,r_n}$ be a finite row of square-integrable real random variables on a probability space, with a filtration $(\mathcal F_{n,k})_{0\le k\le r_n}$. Suppose $|X_{n,k}|\le b_n$ almost surely for every $k$, where $b_n\ge 0$ is deterministic and $b_n\to 0$. For every $\varepsilon>0$, for all sufficiently large $n$,

$$
\sum_{k=1}^{r_n}\mathbb E\!\left[X_{n,k}^2\mathbf 1_{\{|X_{n,k}|>\varepsilon\}}\mid\mathcal F_{n,k-1}\right]=0\qquad\text{almost surely}.
$$

Indeed, once $b_n\le\varepsilon$, each truncated square is zero almost surely. Its conditional expectation is therefore zero almost surely, and each row is a finite sum. No independence or martingale assumption is needed for this implication.

## Depends on

- [Conditional expectation given a σ-field](../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Sources

- Péter Major, [*Central limit theorems for martingales*](https://static.renyi.hu/~major/probability/martingale.pdf), p. 3, condition (1.3). The vanishing bound above makes every summand in that condition zero for large rows.
