# No stationary wealth distribution with i.i.d. earnings when β(1 + r) ≥ 1

In the [household problem with i.i.d. earnings](iid-earnings-euler-inequality.md),
assume $\beta R>1$ or both $\beta R=1$ and $\min_S y<\max_S y$.
Write $A=[\underline a,\infty)$ and give $S$ the discrete topology.
Let $g:A\times S\to A$ be a Borel savings policy such that
$a_{t+1}=g(a_t,s_t)$ and $c_t=R a_t+w y(s_t)-a_{t+1}$ yield an integrable optimum
from every deterministic initial pair.

There is no [stationary wealth–income probability](stationary-cross-sectional-wealth-distribution.md)
for the kernel on $A\times S$ given for Borel $B$ by

$$
Q((a,s),B)=\sum_{j\in S}\pi(j)\mathbf 1_B(g(a,s),j).
$$

Nor does the asset kernel with a fresh income draw,
$P(a,D)=\sum_{s\in S}\pi(s)\mathbf 1_D(g(a,s))$ for Borel $D\subseteq A$,
admit a probability $\nu$ on $A$ satisfying $\nu(D)=\int_A P(a,D)\,d\nu(a)$
for all such $D$. In particular, no stationary asset law with finite mean exists.

## Depends on

- [Household with i.i.d. earnings and integrable optima](iid-earnings-euler-inequality.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)

## Proof depends on

- [Almost sure divergence of consumption and assets when β(1 + r) ≥ 1](precautionary-asset-divergence.md)
- [Dominated convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

- Vanishing mass of bounded asset intervals under any invariant law for $Q$.
- Invariance of $\nu\times\pi$ under $Q$ for any $P$-invariant probability $\nu$, without moment assumptions.

## Sources

For the absence of a stationary asset distribution with non-degenerate i.i.d.
earnings when $\beta R\ge1$:

- [S. Rao Aiyagari, *Uninsured Idiosyncratic Risk and Aggregate Saving* (The Quarterly Journal of Economics 109(3), 1994, §II.B, p. 669, footnote 20)][aiyagari1994uninsured] (not read; unverified).

The formulation for both kernels under the integrable-optimum assumption,
including constant earnings when $\beta R>1$, is derived here.

[aiyagari1994uninsured]: https://doi.org/10.2307/2118417
