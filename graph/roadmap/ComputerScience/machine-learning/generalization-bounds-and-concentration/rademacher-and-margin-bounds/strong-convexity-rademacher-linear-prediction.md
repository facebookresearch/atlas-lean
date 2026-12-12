# Rademacher complexity of linear prediction via strong convexity

Kakade, Sridharan and Tewari bounded the Rademacher complexity of linear predictors constrained by a strongly convex regularizer, giving a unified source of risk and margin bounds for norm-constrained linear prediction.

**Theorem (Kakade–Sridharan–Tewari, 2008).** Let $\|\cdot\|$ be a norm on $\mathbb{R}^d$, $d \ge 1$, with dual norm $\|\cdot\|_*$, let $S \subseteq \mathbb{R}^d$ be closed and convex, and let $F : S \to \mathbb{R}$ be $\sigma$-strongly convex with respect to $\|\cdot\|$, $\sigma > 0$, with $\inf_S F = 0$. For $B > 0$ let $\mathcal{W} = \{x \mapsto \langle w, x \rangle : w \in S,\ F(w) \le B\}$. For every $n \ge 1$ and all $x_1, \ldots, x_n$ with $\|x_i\|_* \le X$, the empirical Rademacher complexity satisfies

$$
\hat{\mathfrak{R}}_n(\mathcal{W}) = \mathbb{E}_\epsilon \sup_{w \in S,\ F(w) \le B} \frac1n \sum_{i=1}^n \epsilon_i \langle w, x_i \rangle \le X\sqrt{\frac{2B}{\sigma n}} .
$$

For example, for the $\ell_1$ ball $\{w : \|w\|_1 \le W\}$ and inputs with $\|x_i\|_\infty \le X$, applying this for $d \ge 2$ with $F(w) = \frac{1}{2}\|w\|_q^2$ and $q = 1 + 1/\ln(2d) \in (1, 2)$ gives $\hat{\mathfrak{R}}_n \le e\, X W\sqrt{\ln(2d)/n}$; for $d = 1$ the class is $\{x \mapsto wx : |w| \le W\}$ and $\hat{\mathfrak{R}}_n \le X W/\sqrt{n}$.

## Expansion

Use the Fenchel–Young inequality: for $\lambda > 0$, $\sup_{F(w) \le B} \langle w, \theta \rangle \le \frac{1}{\lambda}\bigl(B + F^*(\lambda\theta)\bigr)$ with $\theta = \frac1n\sum_i \epsilon_i x_i$. Strong convexity of $F$ makes $F^*$ $\frac1\sigma$-smooth with respect to $\|\cdot\|_*$, so for the martingale $Z_t = \sum_{i \le t} \epsilon_i x_i/n$ one has $\mathbb{E}[F^*(\lambda Z_t) - F^*(\lambda Z_{t-1}) \mid \epsilon_{1:t-1}] \le \lambda^2 X^2/(2\sigma n^2)$, because the linear term has mean zero. Summing over $t \le n$ gives $\mathbb{E}F^*(\lambda Z_n) \le F^*(0) + \lambda^2X^2/(2\sigma n)$ with $F^*(0) = 0$, and optimizing $\lambda$ yields the bound. The $\ell_1$ example uses that $\frac12\|\cdot\|_q^2$ is $(q-1)$-strongly convex with respect to $\|\cdot\|_q$ for $1 < q \le 2$, so here $\sigma = 1/\ln(2d)$; since $\|w\|_q \le \|w\|_1$, the $\ell_1$ ball lies in $\{F \le W^2/2\}$, and the dual exponent $p = 1 + \ln(2d)$ gives $\|x\|_p \le d^{1/p}\|x\|_\infty \le e\,\|x\|_\infty$. Plugging $B = W^2/2$, $\sigma = 1/\ln(2d)$ and $eX$ into the main bound gives the example. (The exponent $q = 1 + 1/\ln(2d)$ matters: for $q > 2$ the function $\frac12\|\cdot\|_q^2$ is not $(q-1)$-strongly convex.)

Key unstated prerequisites needed before this node is ready for formalization:

- Fenchel duality and the equivalence between strong convexity of $F$ and smoothness of $F^*$ in the dual norm.
- Martingale-increment bound for smooth functions of Rademacher sums.
- Strong convexity of $\frac12\|\cdot\|_q^2$ for $1 < q \le 2$.

## Depends on

- [Rademacher generalization bound for bounded function classes](rademacher-generalization-bound.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](rademacher-generalization-bound.md)
- [Rademacher complexity of l1-bounded linear predictors](rademacher-complexity-of-l1-bounded-linear-predictors.md)

## Sources

- S. M. Kakade, K. Sridharan and A. Tewari, "On the complexity of linear prediction: risk bounds, margin bounds, and regularization", Advances in Neural Information Processing Systems 21 (2008), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2008/hash/5b69b9cb83065d403869739ae7f0995e-Abstract.html) (main Rademacher bound for strongly convex constraints and its $\ell_1$ example).
