# Majority Is Stablest

Fix $0 < \rho < 1$. For every $\varepsilon > 0$ there is a
$\tau > 0$ that works in every dimension $n \ge 0$. Let $X$ be uniform on $\{-1,1\}^n$ and
$X^{\oplus i}$ the result of flipping its $i$th sign. If $f : \{-1,1\}^n \to [-1,1]$ has
$\mathbb E[f(X)]=0$ and each coordinate satisfies
$\mathrm{Inf}_i[f] = \mathbb E[((f(X)-f(X^{\oplus i}))/2)^2] \le \tau$, then

$$\mathrm{Stab}_\rho[f] = \mathbb E[f(X) f(Y)] \le \frac{2}{\pi}\arcsin\rho + \varepsilon.$$

Here $Y$ is obtained from $X$ by independently flipping each sign with probability
$(1-\rho)/2$. For $n=0$ the influence condition is empty and the mean forces $f=0$.

## Sources

- [E. Mossel, R. O'Donnell and K. Oleszkiewicz, *Noise stability of functions with low influences: invariance and optimality*, Ann. of Math. 171 (2010), 295–341 (Theorem 4.4, more general form)](<https://arxiv.org/abs/math/0503503>) (not read; unverified).
- [R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014 (Section 5.2, Majority Is Stablest Theorem with error o_τ(1); Chapter 11, proof; Theorem 2.45, odd-majority limit 1 − (2/π) arccos ρ)](<https://arxiv.org/pdf/2105.10386v1>) (not read; unverified).

## Background

- [Sheppard's arcsine formula](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/sheppard-formula/sheppard-quadrant-probability-arcsine.md):
  Sheppard's Formula gives the value $\frac{2}{\pi} \arcsin\rho$ of the limit of
  $\mathrm{Stab}_\rho[\mathrm{Maj}_n]$.
