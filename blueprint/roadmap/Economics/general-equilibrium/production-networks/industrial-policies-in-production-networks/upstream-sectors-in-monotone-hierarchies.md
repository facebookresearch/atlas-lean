# Upstream sectors in monotone hierarchies

A nonnegative $S \times S$ matrix $B$ has the *monotone hierarchy* (MH) property if:

1. its column sums are at most one, $\sum_kB_{ki} \le 1$ for every $i$;
2. it is log-supermodular: $B_{mi}B_{nj} \ge B_{mj}B_{ni}$ for all $m < n$ and $i < j$;
3. for all $m$ and $i < j$,

    $$B_{mi}\bigl(1 - \sum_kB_{kj}\bigr) \ge B_{mj}\bigl(1 - \sum_kB_{ki}\bigr).$$

Equivalently, the $(S+1) \times S$ matrix obtained by appending the row $\bigl(1 - \sum_kB_{kj}\bigr)_j$ is log-supermodular.

Consider a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, with input-output demand matrix $\hat\Omega$ and distortion matrix $D = (1 + \chi_{ij})$, and with $I - D\circ\hat\Omega$ invertible.

**Theorem.**

1. If there are scalars $a, b > 0$ such that $a\,D \circ \hat\Omega$ and $b\,(D \circ \hat\Omega - \hat\Omega)$ have the MH property, then $\xi_i \ge \xi_j$ for all $i < j$.
2. Suppose $\hat\Omega$ has the MH property and is lower triangular. Suppose also that, conditional on the diagonal distortions $(\chi_{kk})_k$, the off-diagonal $\chi_{ij}$ are i.i.d. with a distribution of finite support in $[0, \bar\chi]$, and $\chi_{ij} \ge \chi_{ii}$ almost surely. Then $E[\xi_i] \ge E[\xi_j]$ for all $i < j$.

The source also proves two lemmas on MH matrices: a product of two MH matrices is MH, and the column sums of an MH matrix are nonincreasing, $\sum_mA_{mi} \ge \sum_mA_{mj}$ for $i < j$.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md)

## Proof sketch

A proof must:

- prove the two MH lemmas, through the column-stochastic extension of each matrix by its deficit row, and the log-supermodular sum lemma (Appendix A.10, Lemma 4). That lemma says log-supermodular nonnegative $a_{mi}$ with equal column totals have first-order stochastically ordered partial sums, and so order the sums against nonincreasing sequences;
- for part 1, expand $\xi^{\top} = \delta(\hat\omega^F)^{\top}\sum_n(D\circ\hat\Omega)^n$ using [distortion centrality accumulates upstream](distortion-centrality-accumulates-upstream.md), and show that each term is nonincreasing in the sector index using the MH property of the powers. The role of $b(D\circ\hat\Omega - \hat\Omega)$ is to control the final-demand vector $\hat\omega^F = \mathbf 1 - \hat\Omega^{\top}\mathbf 1$;
- for part 2, take expectations over the i.i.d. off-diagonal distortions, and reduce to part 1 for the expected matrix together with a symmetry argument.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section 5.1, Definition 8 and Proposition 4; Appendix A.10 with Lemmas 4–6. Locators are to the working paper draft of October 2017, whose text was read; the published numbering was not checked. Pages 30–32 and 61–64.
