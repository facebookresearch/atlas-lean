# Upstream sectors in hierarchical networks

Consider a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, with input-output demand matrix $\hat\Omega$ and distortion matrix $D = (1 + \chi_{ij})$, and with $I - D\circ\hat\Omega$ invertible. Following the source's Definition 3, a matrix $A = (a_{ki})$ has *nonincreasing partial column sums* if $\sum_{k \le K} a_{ki} \ge \sum_{k \le K} a_{kj}$ for all $i < j$ and $K \le S$.

**Theorem.**

1. If $\hat\Omega$ and $(D \circ \hat\Omega - \hat\Omega)$ have nonincreasing partial column sums, $\sum_{k \le K}a_{ki} \ge \sum_{k \le K}a_{kj}$ for all $i < j$ and $K \le S$, then $\xi_i \ge \xi_j$ for all $i < j$.
2. Suppose $\hat\Omega$ is lower triangular and has nonincreasing partial column sums. Suppose also that, conditional on the diagonal distortions $(\chi_{kk})_k$, the off-diagonal $\chi_{ij}$ are i.i.d. with a distribution of finite support in $[0, \bar\chi]$, and $\chi_{ij} \ge \chi_{ii}$ almost surely. Then $E[\xi_i] \ge E[\xi_j]$ for all $i < j$.

The page assumes that the off-diagonal distortions are i.i.d. conditional on the diagonal distortions, with finite support in $[0, \bar\chi]$; Case 2 of the source's Proposition 5 assumes i.i.d. cross-sector distortions without these two conditions.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md)

## Proof sketch

A proof expands $\xi^{\top} = \delta(\hat\omega^F)^{\top}\sum_n(D\circ\hat\Omega)^n$ using [distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md) and shows that nonincreasing partial column sums preserve the ordering of terms across $i < j$, taking expectations over the i.i.d. off-diagonal distortions in part 2.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section IV.A, Definition 3 (p. 1910) and Proposition 5 (p. 1911).
