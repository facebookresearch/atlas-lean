# Computational lower bounds for sparse PCA detection from planted clique

For sparse principal component detection under sub-Gaussian-type variance concentration, the optimal detection level is $\sqrt{k\log d/n}$ for all tests but at least $\sqrt{k^\alpha/n}$ for polynomial-time tests under a planted clique hypothesis, with $\sqrt{k^2\log d/n}$ attained by a semidefinite test.

Observe $X_1, \dots, X_n$ i.i.d. in $\mathbb{R}^d$ with empirical variance $\hat V_n(u) = \frac1n\sum_i(u^\top X_i)^2$ along unit vectors $u$. Fix $\delta \in (0, 1/3)$. All laws considered are centered at zero. $\mathcal{D}_0$ is the set of zero-mean laws $P_0$ with $\sup_{u}P_0^{\otimes n}\big(|\hat V_n(u) - 1| > 4\sqrt{\log(1/\nu)/n} + 4\log(1/\nu)/n\big) \le \nu$ for all $\nu \in (0,1)$; $\mathcal{D}_1^k(\theta)$ is the union over $k$-sparse unit $v$ of the zero-mean laws $P_v$ with $P_v^{\otimes n}\big(\hat V_n(v) - (1+\theta) < -2\sqrt{2\theta k\log(2/\nu)/n} - 4\log(2/\nu)/n\big) \le \nu$ for all $\nu \in (0,1)$. A test has maximum error $\sup_{P_0, P_1}P_0^{\otimes n}(\psi = 1) \vee P_1^{\otimes n}(\psi = 0)$. Let $R_0 = \{(d,n,k) : 15\sqrt{k\log(6ed/\delta)/n} \le 1,\ k \le d^{0.49}\}$ and, for $\mu \in (0,1)$, $R_\mu = R_0 \cap \{k \ge n^\mu\} \cap \{n < d\}$. Hypothesis APC: for all $0 < a < b < 1$ and all randomized polynomial-time tests $\xi$ for planted clique on $m$ vertices with clique size $\kappa$, there is $\Gamma > 0$ such that $\xi$ has maximum error at least $1.2\delta$ whenever $m^{a/2} < \Gamma\kappa < m^{b/2}$.

**Theorem (Berthet-Rigollet).** (i) Over all tests, $\theta^\ast = \sqrt{k\log d/n}$ is the optimal detection rate on $R_0$: for every $\varepsilon > 0$ there is $C_\varepsilon$ such that if $\theta < \sqrt{k\log(C_\varepsilon d/k^2 + 1)/n}$ every test has maximum error at least $1/2 - \varepsilon$, while the $k$-sparse eigenvalue test succeeds at level $\delta$ for $\theta$ of order $\sqrt{k\log d/n}$. (ii) A polynomial-time semidefinite test has maximum error at most $\delta$ whenever $\theta \ge 23\sqrt{k^2\log(4d^2/\delta)/n}$ (and this is at most $1$). (iii) Fix $\alpha \in [1,2)$ and $\mu \in (0, 1/(4 - \alpha))$. Conditionally on Hypothesis APC, the optimal detection rate $\theta^\circ$ over randomized polynomial-time tests satisfies $\sqrt{k^\alpha/n} \lesssim \theta^\circ \lesssim \sqrt{k^2\log d/n}$ for $(d, n, k) \in R_\mu$.

## Expansion

The statistical bounds compare the $k$-sparse largest eigenvalue under the two classes, and use a mixture over random sparse directions for the lower bound. The computational bound is a randomized polynomial-time reduction (the bottom-left transformation) from planted clique on $2m$ vertices to samples whose law lies in $\mathcal{D}_0$ under the null and in $\mathcal{D}_1^k(L\theta_\alpha)$ under the planted alternative, with total-variation loss at most $\delta/5$; a polynomial-time test beating $\theta_\alpha = \sqrt{k^\alpha/n}$ would therefore violate Hypothesis APC with $a = 2\mu$ and $b = 1 - (2-\alpha)\mu$. A good expansion adds pages for the variance-concentration classes and the bottom-left transformation.

## Depends on

None.

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)

## Sources

- Quentin Berthet, Philippe Rigollet, *Complexity theoretic lower bounds for sparse principal component detection*, Proceedings of the 26th Annual Conference on Learning Theory, PMLR 30 (2013), Theorems 3, 5 and 7, Corollaries 4 and 9, and Hypothesis APC. [https://proceedings.mlr.press/v30/Berthet13.html](https://proceedings.mlr.press/v30/Berthet13.html)
- Quentin Berthet, Philippe Rigollet, *Optimal detection of sparse principal components in high dimension*, Annals of Statistics 41(4) (2013), statistical upper and lower bounds and the semidefinite test under Gaussian-type assumptions. <https://doi.org/10.1214/13-AOS1127>
