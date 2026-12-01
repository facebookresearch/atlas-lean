# The partial Euler product to the right of $1/2$

Let the Euler factors $G_p$, with $|\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p$, and the partial products
$G(U, s) = \prod_{p \le U} G_p(s)$ be as in [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md).

**Lemma.** For every real $U$, $G(U, \cdot)$ is holomorphic on the half-plane $\operatorname{Re} s > 1/2$, bounded on
$\operatorname{Re} s \ge a$ for every $a > 1/2$, and $G(U, 1) \ne 0$.

## Proof

For $\operatorname{Re} s \ge a > 1/2$, $|\alpha'_p p^{-s}|, |\beta'_p p^{-s}| \le p^{1/2 - a} < 1$, so the denominators of the
finitely many factors $G_p$, $p \le U$, do not vanish there, and each factor is bounded by
$\bigl((1 + p^{1/2 - a})/(1 - p^{1/2 - a})\bigr)^2$. At $s = 1$, $|\alpha_p|/p, |\beta_p|/p \le p^{-1/2} < 1$, so the
numerators do not vanish either.

## Depends on

- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $G_p$ and $G(U, s)$

## Proof depends on

- [Modulus of a complex power of a positive real](../../../../zeta-l-functions/dirichlet-l-functions/perron-s-formula/norm-cpow-of-real.md), for $|p^{-s}| = p^{-\operatorname{Re} s}$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.2 (p. 315),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): "pour $\operatorname{Re} s \ge 3/4$" and $G(U, 1) \ne 0$.
