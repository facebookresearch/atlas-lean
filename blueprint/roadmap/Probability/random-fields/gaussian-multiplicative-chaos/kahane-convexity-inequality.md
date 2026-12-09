# Kahane's convexity inequality for Gaussian multiplicative chaos

If two centered Gaussian vectors satisfy pointwise covariance domination $\mathbb{E}[X_i X_j] \le \mathbb{E}[Y_i Y_j]$ for all $i, j$, then for every smooth convex function $F$ of polynomial growth, $\mathbb{E}[F(\sum_i p_i e^{X_i - \frac{1}{2}\operatorname{Var}(X_i)})] \le \mathbb{E}[F(\sum_i p_i e^{Y_i - \frac{1}{2}\operatorname{Var}(Y_i)})]$.

Let $n \ge 1$, let $X = (X_1, \dots, X_n)$ and $Y = (Y_1, \dots, Y_n)$ be centered jointly Gaussian random vectors in $\mathbb{R}^n$ such that

$$
\mathbb{E}[X_i X_j] \le \mathbb{E}[Y_i Y_j] \qquad \text{for all } 1 \le i, j \le n,
$$

and let $p_1, \dots, p_n > 0$ be positive weights. Let $F : (0, \infty) \to \mathbb{R}$ be a $C^2$ function whose derivatives satisfy $|F(x)| + |F'(x)| + |F''(x)| \le C(1 + x^a + x^{-a})$ for some $C, a > 0$ (or more generally any convex function on $[0, \infty)$ with at most polynomial growth at infinity).

1. **Convex comparison:** If $F$ is convex ($F'' \ge 0$), then

$$
\mathbb{E}\!\left[F\!\left(\sum_{i=1}^n p_i \exp\!\left(X_i - \frac{1}{2}\operatorname{Var}(X_i)\right)\right)\right] \le \mathbb{E}\!\left[F\!\left(\sum_{i=1}^n p_i \exp\!\left(Y_i - \frac{1}{2}\operatorname{Var}(Y_i)\right)\right)\right].
$$

2. **Concave comparison:** If $F$ is concave ($F'' \le 0$), the inequality reverses.

3. **Continuum corollary for GMC:** By discrete approximation, if $h^{(1)}, h^{(2)}$ are centered Gaussian fields on a bounded domain $D \subset \mathbb{R}^d$ with regularizations satisfying $\operatorname{Cov}(h_\varepsilon^{(1)}(x), h_\varepsilon^{(1)}(y)) \le \operatorname{Cov}(h_\varepsilon^{(2)}(x), h_\varepsilon^{(2)}(y))$ for all $x, y \in D$, then $\mathbb{E}[F(M_{\gamma, \varepsilon}^{(1)}(A))] \le \mathbb{E}[F(M_{\gamma, \varepsilon}^{(2)}(A))]$ for every Borel $A \subseteq D$ and convex $F$ of polynomial growth, enabling comparison of arbitrary log-correlated fields against exact-scaling star-scale-invariant fields.

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)

## Proof depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)

## Sources

- J.-P. Kahane, *Sur le chaos multiplicatif*, Ann. Sci. Math. Québec 9 (1985), 105–150, Section 2.
- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorem 2.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge Univ. Press (2025), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3.
