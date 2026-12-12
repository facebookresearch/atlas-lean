# Validated Chebyshev radii-polynomial error bound for periodic orbits

For a polynomial ODE boundary-value problem formulated in domain-decomposed weighted Chebyshev space $X_\nu$, checking negativity of the finitely many radii polynomials at a positive radius $\hat{r}$ certifies a unique exact periodic orbit and uniform $C^0$ and frequency error bounds of size $\hat{r}$.

**Theorem (van den Berg–Sheombarsing, Theorem 1, Corollary 1, and Proposition 6).** Let $X_\nu = \mathbb{R} \times \prod_{i=1}^m \ell^1_{(\nu_i, n)}$ ($\nu_i > 1$), let $T(x) = x - A F(x)$ be the Chebyshev Newton-like operator based at an approximate zero $\hat{x} = (\hat{\omega}, \hat{a}_1, \dots, \hat{a}_m)$ of $F_N$, and let $Y_0, Y_{i,j} \ge 0$ and polynomial bounds $Z_0(r), Z_{i,j}(r) \ge 0$ ($1 \le i \le m$, $1 \le j \le n$) satisfy

$$
|\Pi_0(T(\hat{x}) - \hat{x})| \le Y_0, \qquad \sup_{x_1, x_2 \in B_r(0)} |\Pi_0 DT(\hat{x} + x_1) x_2| \le Z_0(r),
$$

$$
\|\Pi_{i,j}(T(\hat{x}) - \hat{x})\|_{\nu_i} \le Y_{i,j}, \qquad \sup_{x_1, x_2 \in B_r(0)} \|\Pi_{i,j} DT(\hat{x} + x_1) x_2\|_{\nu_i} \le Z_{i,j}(r)
$$

for all $r > 0$. Define the radii polynomials $p_0(r) := Z_0(r) + Y_0 - r$ and $p_{i,j}(r) := Z_{i,j}(r) + Y_{i,j} - r$.

If there exists $\hat{r} > 0$ such that $p_0(\hat{r}) < 0$ and $p_{i,j}(\hat{r}) < 0$ for all $1 \le i \le m$ and $1 \le j \le n$, then $T : B_{\hat{r}}(\hat{x}) \to B_{\hat{r}}(\hat{x})$ is a contraction with a unique fixed point $x^* = (\omega^*, a^*_1, \dots, a^*_m) \in B_{\hat{r}}(\hat{x})$ satisfying $F(x^*) = 0$. Moreover, the corresponding exact periodic orbit $u^* : [0, 1] \to \mathbb{R}^n$ and finite Chebyshev approximation $\hat{u}$ obey the rigorous uniform and frequency error bounds

$$
\|u^* - \hat{u}\|_\infty \le \hat{r}, \qquad |\omega^* - \hat{\omega}| \le \hat{r}.
$$

## Depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Finite-dimensional reduction and approximate inverse for Chebyshev operators](finite-truncation-projection-and-tail-operator-bounds.md)

## Proof depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Finite-dimensional reduction and approximate inverse for Chebyshev operators](finite-truncation-projection-and-tail-operator-bounds.md)

## Sources

- J. B. van den Berg and R. Sheombarsing, *Rigorous numerics for ODEs using Chebyshev series and domain decomposition*, J. Comput. Dyn. 8(3) (2021), 353–401, Section 3.3, Theorem 1, Corollary 1, and Proposition 6, [DOI:10.3934/jcd.2021015](https://doi.org/10.3934/jcd.2021015).
