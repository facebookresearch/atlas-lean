# The local Euler factors at inert and ramified primes

Let $-d$ be a fundamental discriminant, $K = \mathbb{Q}(\sqrt{-d})$, and let $G = \prod_p G_p$, with
$G_p(s) = (1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})/\bigl((1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})\bigr)$, satisfy Oesterlé's
conditions (C1) and (C2) of [the bound for $J(U^*)$](../bound-for-j-u-star.md) and [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md).

**Lemma.** On the half-plane $\operatorname{Re} s > 1/2$: if $p$ is inert in $K$, then $G_p(s) = 1$; if $p$ is ramified in
$K$, then $G_p(s) = (1 + a p^{-s})(1 + b p^{-s})$ for some $a$, $b$ each equal to one of $\alpha_p$, $\beta_p$ or $0$, so that
$|a|, |b| \le \sqrt p$.

*Remark.* At a ramified prime the parameters $\alpha'_p$, $\beta'_p$ themselves need not vanish: a factor of the numerator may
cancel a factor of the denominator, as for $\alpha_p = \alpha'_p$; only the reduced form of $G_p$ is determined. The equalities
are stated on $\operatorname{Re} s > 1/2$, where the denominators of $G_p$ do not vanish by (C2).

## Proof

Compare the Dirichlet coefficients at the powers of $p$ on both sides of the Euler product: by (C1) the coefficients of
$G$ at $p^k$ vanish for $p$ inert and $k \ge 1$, and for $p$ ramified and $k \ge 3$; with $|\alpha'_p|, |\beta'_p| \le \sqrt p$ from (C2),
the expansion of $G_p$ in powers of $p^{-s}$ is a polynomial of degree $0$, respectively at most $2$, and comparing roots
of the numerator and denominator gives the stated shapes after cancellation.

## Depends on

- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for (C1)
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for (C2) and $G_p$

## Proof depends on

- [Oesterlé's Euler factors with vanishing high coefficients](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor-eq-of-euler-factor-coeff-eq.md), for the shape of $G_p$ once its coefficients vanish from degree $1$, respectively $3$, on

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): the conditions (C1) and (C2) of §3 (p. 314), as used in §3.5.
