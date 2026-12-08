# Kolmogorov distance between two normals

This page bounds the Kolmogorov distance between two normal distributions, in terms of the gap between their means and the gap between their variances. This is the degenerate case of a normal mixture, where the conditional mean and the conditional variance are constants.

Notation. $N(m,\tau^2)$ is the normal law with mean $m$ and variance $\tau^2$. For probability laws $P,Q$ on $\mathbb R$, the Kolmogorov distance is $d_K(P,Q)=\sup_{x\in\mathbb R}\big|P((-\infty,x])-Q((-\infty,x])\big|$.

**Lemma.** Let $m,\mu\in\mathbb R$ and $\tau,\sigma>0$. Let $X\sim N(m,\tau^2)$, so that for any $\sigma$-algebra $\mathscr G$ independent of $X$ the conditional mean is $\mathbb E(X\mid\mathscr G)\equiv m$ and the conditional variance is $\mathbb V(X\mid\mathscr G)\equiv\tau^2$. In the degenerate case of two normals, $d_K\big(N(m,\tau^2),N(\mu,\sigma^2)\big)\le\sigma^{-2}|\sigma^2-\tau^2|+\frac{\sqrt{2\pi}}{4\sigma}|\mu-m|$.

## Expansion

Stein's method for $N(\mu,\sigma^2)$ uses the characterizing equation $\mathbb E[\sigma^2f'(Z)-(Z-\mu)f(Z)]=0$. Here $X$ is exactly normal with the constant parameters $(M,S^2)=(m,\tau^2)$. Plug in the solution $f_h$ of the Stein equation for a test function $h$, an indicator of a half-line. The error then becomes

$$\mathbb E\big[(\sigma^2-S^2)f_h'(X)\big]+\mathbb E\big[(\mu-M)f_h(X)\big].$$

The standard bounds on $\|f_h\|_\infty$ and $\|f_h'\|_\infty$ then give the two terms of the bound directly.

## Sources

- K. Bartoszek, T. Erhardsson, "Normal approximation for mixtures of normal distributions and the evolution of phenotypic traits", arXiv:1912.03561 (2019). <https://doi.org/10.48550/arXiv.1912.03561> — Remark 2.1 (Section 2).
- Published version: K. Bartoszek, T. Erhardsson, "Normal approximation for mixtures of normal distributions and the evolution of phenotypic traits", Advances in Applied Probability 53 (2021), 162–188, <https://doi.org/10.1017/apr.2020.53>. — Remark 2.1 (Section 2).
