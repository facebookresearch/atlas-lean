# Hill's gene-flow theorem for response with overlapping generations

With overlapping generations, if the mean breeding values of sex-age classes obey $G(t+1)=P(G(t)+s)$ for a stochastic gene-flow matrix $P$ and constant parental superiorities $s$, all classes grow asymptotically at the common rate $\pi^\top s$ per period, $\pi$ the stationary vector of $P$.

Let the population be divided into finitely many sex-age classes observed once per period (the time unit), let $P$ be the gene-flow matrix whose entry $P_{uv}\ge0$ is the proportion of genes of class $u$ at period $t+1$ derived from class $v$ at period $t$ (rows sum to one; ageing classes copy their predecessor, newborn classes receive genes from parental classes), assume $P$ is irreducible and aperiodic with stationary probability vector $\pi$ ($\pi^\top P=\pi^\top$), and let $s_v$ be the constant mean superiority of the transmitting individuals of class $v$ over their class mean, with $s_v=0$ for classes that only age.

**Theorem (Hill, 1974).** Under the hypotheses above, if the vector $G(t)$ of class mean breeding values satisfies $G(t+1)=P\,(G(t)+s)$, then for every class $u$

$$
\lim_{t\to\infty}\bigl(G_u(t+1)-G_u(t)\bigr)=\pi^\top Ps=\pi^\top s,
$$

and the differences $G_u(t)-G_v(t)$ converge, so all classes advance in parallel. The rate is per period; multiplying by the mean generation interval in periods gives the rate per generation.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [Effective population size with overlapping generations](../../../population-genetics/effective-population-size/effective-size-with-overlapping-generations.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sex-age classes and the stochastic gene-flow matrix P.
2. Response recursion G_{t+1} = P G_t + selection superiorities.
3. Perron-Frobenius limit giving the asymptotic rate.

## Sources

- [W. G. Hill, *Prediction and evaluation of response to selection with overlapping generations*, Animal Production 18 (1974), 117-139](https://doi.org/10.1017/S0003356100017372)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
