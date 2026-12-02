# The injectivity diameter of a reduced period matrix

Let $g \ge 1$ and let $\Omega = X + iY$ be a point of Siegel's fundamental domain $\mathfrak{F}_g$
(conditions S. 1–S. 3 of Igusa, *Theta functions*, Chapter V, §4), with $X$ and $Y$ real. For $m,
n \in \mathbb{Z}^g$ put

$$N(m, n) = {}^t(m + X n)\, Y^{-1} (m + X n) + {}^t n Y n,$$

the value $H(\gamma, \gamma) = {}^t \bar\gamma\, Y^{-1} \gamma$ at $\gamma = m + \Omega n$ of the
hermitian form $H(z, z') = {}^t \bar z\, Y^{-1} z'$ on $\mathbb{C}^g$, and let $\rho(\Omega) =
\min_{(m, n) \ne (0, 0)} \sqrt{N(m, n)}$. With $\lambda_1(Y^{-1}) = \min_{m \in \mathbb{Z}^g
\setminus \{0\}} \sqrt{{}^t m Y^{-1} m}$ the
[first minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md)
of $\mathbb{Z}^g$ for the norm of $Y^{-1}$,

$$\min\Bigl(\rho(\Omega), \sqrt{\frac{\pi}{3g}}\Bigr) = \min\Bigl(\lambda_1(Y^{-1}),
\sqrt{\frac{\pi}{3g}}\Bigr).$$

This is Autissier's Lemme 3.2, stated in the coordinates in which $T_A = \mathbb{C}^g$, $\Gamma_A
= \mathbb{Z}^g + \Omega \mathbb{Z}^g$ and $H$ is the Riemann form of the principal polarization,
so that $\rho(\Omega)$ is the [injectivity diameter](complex-uniformization-and-riemann-form.md)
$\rho(A; L)$. For $g = 1$, $\Omega = \tau$ with $\lvert \operatorname{Re} \tau \rvert \le 1/2$ and
$\lvert \tau \rvert \ge 1$, and $N(m, n) = \lvert m + n \tau \rvert^2 / Y \ge 1/Y$, as $\lvert m + n \tau \rvert \ge 1$ for
$(m, n) \ne (0, 0)$, with equality at $(m, n) = (1, 0)$, so $\rho(\Omega)
= 1/\sqrt{Y} = \lambda_1(Y^{-1})$. For $g \ge 2$ and $n \ne 0$, $N(m, n) \ge {}^t n Y n \ge \sqrt 3
/ 2 \ge \pi / (3g)$ by the [bound on Siegel's fundamental domain](first-minimum-on-siegel-s-fundamental-domain.md),
while for $n = 0$, $N(m, 0) = {}^t m Y^{-1} m \ge \lambda_1(Y^{-1})^2$; hence $\min(\rho(\Omega),
\sqrt{\pi/(3g)}) \ge \min(\lambda_1(Y^{-1}), \sqrt{\pi/(3g)})$. Conversely $N(m', 0) = \lVert m'
\rVert_{Y^{-1}}^2 \ge \rho(\Omega)^2$ for every $m' \in \mathbb{Z}^g \setminus \{0\}$, so
$\lambda_1(Y^{-1}) \ge \rho(\Omega)$. Siegel's fundamental domain is `Siegel.fundamentalDomain` in
the Lean library, which has no page yet.

## Depends on

- [First minimum](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md),
  for $\lambda_1(Y^{-1})$

## Proof depends on

- [First minimum of the imaginary part on Siegel's fundamental domain](first-minimum-on-siegel-s-fundamental-domain.md)

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: Lemme 3.2 and its proof, p. 6, with the bound
  $\lambda_1(Y)^2 \ge \sqrt 3 / 2$ of p. 5. The published version, Math. Z. 273 (2013), 355–361,
  <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
