# Minimax rates for learning distributions with generative adversarial networks

Estimating a density in a nondegenerate Sobolev ball on the cube under the adversarial loss of a Sobolev discriminator class has minimax rate n^{-(alpha+beta)/(2 alpha+d)} or n^{-1/2}, whichever is larger.

**Theorem (minimax rates for learning distributions under Sobolev adversarial losses).** Let $\Omega = [0, 1]^d$. For integers $\alpha \ge 0$ and $q \in [1, \infty]$ and a radius $r \ge 0$, the Sobolev class is

$$
W^{\alpha, q}(r) = \Bigl\{ f : \Omega \to \mathbb{R} \ : \ \Bigl( \sum_{|\gamma| \le \alpha} \| D^{(\gamma)} f \|_q^q \Bigr)^{1/q} \le r \Bigr\}, \qquad W^\alpha(r) = W^{\alpha, 2}(r),
$$

with $D^{(\gamma)}$ the weak derivative of multi-index $\gamma$; for $q = 2$ the class extends to real $\alpha \ge 0$ through the Fourier characterization $\|\mathcal{F}^{-1}[(1 + |\xi|^2)^{\alpha/2} \mathcal{F} f]\|_2 \le r$. Let $\mathcal{G} = \{ \nu : p_\nu \in W^\alpha(r) \}$ be the probability measures on $\Omega$ whose density lies in $W^\alpha(r)$, with $r > 1$, and measure error by

$$
d_{\mathcal{F}}(\mu, \nu) = \sup_{f \in \mathcal{F}} \mathbb{E}_{\mu} f - \mathbb{E}_{\nu} f, \qquad \mathcal{F} = W^{\beta}(1), \ \beta \ge 0 .
$$

Then, from $n$ i.i.d. samples of $\nu$,

$$
\inf_{\tilde\nu_n} \sup_{\nu \in \mathcal{G}} \mathbb{E}\, d_{\mathcal{F}}(\nu, \tilde\nu_n) \asymp n^{-\frac{\alpha + \beta}{2\alpha + d}} \vee n^{-\frac12},
$$

where the infimum is over all estimators and the constants depend on $d, \alpha, \beta$ and $r$. The condition $r > 1$ makes the class nondegenerate: every density has $\|p_\nu\|_2 \ge \int p_\nu = 1$, so for $r = 1$ the class contains only the uniform density and the minimax risk is zero, and for $r < 1$ it is empty.

## Expansion

The upper bound uses a projection estimator in the trigonometric basis, truncated at the frequency that balances the bias $J^{-(\alpha+\beta)}$ against the variance $\sqrt{J^d / n}$ in the dual Sobolev norm, and the parametric term comes from the coefficients of low frequency. The nonparametric lower bound uses Fano's inequality with localized bump perturbations of the uniform density, which stay in the class because $r > 1$ leaves room around the uniform density; the parametric lower bound is a two-point argument. The source also gives an oracle inequality for GAN estimators with network classes and results under other losses, which are not part of this page. Pages needed: integral probability metrics, the dual Sobolev norm in the Fourier basis, the projection estimator, and the Fano and two-point lower bounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Liang, *How well generative adversarial networks learn distributions*, Journal of Machine Learning Research 22(228), 1-41, 2021; numbering of arXiv:1811.03179v4, Definition 1 and Theorem 4. <https://arxiv.org/abs/1811.03179v4>
