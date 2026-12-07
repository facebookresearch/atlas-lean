# Gordon's min-max Gaussian comparison inequality

Gordon's min-max inequality extends Slepian and Sudakov–Fernique to two-index Gaussian arrays: smaller increments within each row and larger increments across distinct rows imply $\mathbb{E}[\min_i \max_j X_{ij}] \le \mathbb{E}[\min_i \max_j Y_{ij}]$.

Let $m, n \ge 1$ be integers, and let $X = (X_{ij})_{1 \le i \le m,\, 1 \le j \le n}$ and $Y = (Y_{ij})_{1 \le i \le m,\, 1 \le j \le n}$ be two centered Gaussian random matrices in $\mathbb{R}^{m \times n}$.

**Theorem (Gordon, 1985, Theorem 1.1 and Corollary 1.2; Vershynin, Exercise 7.2.14).** Assume that

$$
\mathbb{E}\bigl[(X_{ij} - X_{ik})^2\bigr] \le \mathbb{E}\bigl[(Y_{ij} - Y_{ik})^2\bigr] \qquad \text{for all } 1 \le i \le m \text{ and all } 1 \le j, k \le n,
$$

$$
\mathbb{E}\bigl[(X_{ij} - X_{i'k})^2\bigr] \ge \mathbb{E}\bigl[(Y_{ij} - Y_{i'k})^2\bigr] \qquad \text{for all } 1 \le i \neq i' \le m \text{ and all } 1 \le j, k \le n.
$$

Then:

1. (Expectation min-max comparison, no equal-variance assumption.)

$$
\mathbb{E}\Bigl[\min_{1 \le i \le m} \max_{1 \le j \le n} X_{ij}\Bigr] \le \mathbb{E}\Bigl[\min_{1 \le i \le m} \max_{1 \le j \le n} Y_{ij}\Bigr].
$$

2. (Tail min-max comparison under equal variances.) If in addition $\mathbb{E}[X_{ij}^2] = \mathbb{E}[Y_{ij}^2]$ for all $(i, j)$ (so $\mathbb{E}[X_{ij} X_{ik}] \ge \mathbb{E}[Y_{ij} Y_{ik}]$ within rows and $\mathbb{E}[X_{ij} X_{i'k}] \le \mathbb{E}[Y_{ij} Y_{i'k}]$ across distinct rows), then for every real array $(t_{ij})$ and every scalar threshold $t \in \mathbb{R}$,

$$
\mathbb{P}\Bigl(\bigcap_{i = 1}^{m} \bigcup_{j = 1}^{n} \{X_{ij} \ge t_{ij}\}\Bigr) \le \mathbb{P}\Bigl(\bigcap_{i = 1}^{m} \bigcup_{j = 1}^{n} \{Y_{ij} \ge t_{ij}\}\Bigr),
\qquad
\mathbb{P}\Bigl(\min_{1 \le i \le m} \max_{1 \le j \le n} X_{ij} \ge t\Bigr) \le \mathbb{P}\Bigl(\min_{1 \le i \le m} \max_{1 \le j \le n} Y_{ij} \ge t\Bigr).
$$

Note the boundary checks: at $m = 1$, parts 1 and 2 reduce to Sudakov–Fernique and Slepian respectively; at $n = 1$, replacing $(X, Y)$ by $(-X, -Y)$ recovers the opposite-direction comparison for $\max_i (-X_{i1}) = -\min_i X_{i1}$.

## Depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): Kahane's Gaussian interpolation inequality
- [Slepian's Gaussian comparison lemma](slepian-gaussian-comparison-lemma.md): single-row ($m = 1$) tail comparison
- [Sudakov–Fernique Gaussian comparison inequality](sudakov-fernique-comparison-inequality.md): single-row ($m = 1$) expectation comparison

## Proof depends on

- [Kahane's Gaussian interpolation inequality](kahane-gaussian-interpolation-inequality.md): Kahane interpolation applied to smooth min-max indicators $f(x) = \prod_i (1 - \prod_j h_{ij}(x_{ij}))$ and nested log-sum-exp approximations

## Sources

- Y. Gordon, "Some inequalities for Gaussian processes and applications", *Israel Journal of Mathematics* 50 (1985), 265–289, Theorem 1.1 and Corollary 1.2, [doi:10.1007/BF02759761](https://doi.org/10.1007/BF02759761).
- J.-P. Kahane, "Une inégalité du type de Slepian et Gordon sur les processus gaussiens", *Israel Journal of Mathematics* 55 (1986), 109–110, [doi:10.1007/BF02772698](https://doi.org/10.1007/BF02772698).
