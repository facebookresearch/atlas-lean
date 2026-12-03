# Path-dependent SDE of an updating function

Let $\Phi : \Omega_{E,d} \to C_E$ be a continuous [updating function](updating-function.md), and let $\hat b : [0, \infty) \times E \to \mathbb{R}^d$ and
$\hat\sigma : [0, \infty) \times E \to \mathbb{R}^{d \times d}$ be measurable. A *weak solution* of

$$
\hat Y_t = \int_0^t\hat b(s, \hat Z_s)\,ds + \int_0^t\hat\sigma(s, \hat Z_s)\,d\hat W_s,\qquad \hat Z = \Phi(\hat Z_0, \hat Y),\qquad t \ge 0,
$$

is a filtered probability space $(\hat\Omega, \hat{\mathcal F}, (\hat{\mathcal F}_t), \hat P)$ supporting a continuous adapted $\mathbb{R}^d$-valued process $\hat Y$, a continuous
adapted $E$-valued process $\hat Z$ and a $d$-dimensional $(\hat{\mathcal F}_t)$-[Brownian motion](../../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $\hat W$ such that, for every $t$,
$\int_0^t(|\hat b(s, \hat Z_s)| + |\hat\sigma(s, \hat Z_s)|^2)\,ds$ $< \infty$ almost surely, the equations hold almost surely, and the stochastic integral is the vector
whose $i$-th coordinate is $\sum_{j=1}^{d}\int_0^t\hat\sigma_{ij}(s, \hat Z_s)\,d\hat W^j_s$, each term the
[stochastic integral against the continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md) $\hat W^j$.

An $\mathbb{R}^d$-valued Itô process $Y_t = \int_0^t b_s\,ds + \int_0^t\sigma_s\,dW_s$, with $W$ an $r$-dimensional Brownian motion and $b$, $\sigma$ progressive
for its filtration with $E\int_0^t(\|b_s\| + \|\sigma_s\sigma_s^{\top}\|)\,ds < \infty$ for all $t$, together with an $E$-valued $Z_0$, is *mimicked* by such a weak
solution if $\hat Z_t$ under $\hat P$ has the same law as $Z_t = \Phi_t(Z_0, Y)$ under $P$ for every $t \ge 0$.

## Depends on

- [Updating function](updating-function.md)
- [Multidimensional Brownian motion](../../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- G. Brunick and S. Shreve, "Mimicking an Itô process by a solution of a stochastic differential equation", *The Annals of Applied Probability* 23(4):1584–1628, 2013, <https://doi.org/10.1214/12-aap881>, Theorem 3.6: the Itô process (3.6) and its integrability condition, and the weak-solution objects in (3.8) and the conclusion that $\hat Z_t$ and $Z_t$ have the same law. The source takes $b$ and $\sigma$ adapted; this page takes them progressive, the hypothesis of the stochastic integral page, and writes the vector integral coordinatewise. Theorem 3.6 itself (existence of a mimicking weak solution with $\hat b(t, Z_t) = E[b_t \mid Z_t]$ and $\hat\sigma\hat\sigma^{\top}(t, Z_t)$ $= E[\sigma_t\sigma_t^{\top} \mid Z_t]$) is not stated here.
