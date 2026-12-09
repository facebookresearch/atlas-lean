# The local Euler factors at inert and ramified primes

Let $-d$ be a fundamental discriminant, $K = \mathbb{Q}(\sqrt{-d})$, $\chi = \left(\frac{-d}{\cdot}\right)$, and $\nu(n) = \sum_{e \mid n} |\mu(e)| \chi(n/e)$ the coefficients of $\zeta_K(s)/\zeta(2s)$. Let $G(s) = \sum_{n \ge 1} g_n n^{-s}$ converge absolutely for $\operatorname{Re} s > 3/2$ and equal there $\prod_p G_p(s)$, with $G_p(s) = (1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})/\bigl((1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})\bigr)$ and $|\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p$ (Oesterlé's condition (C2), as in [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md)). Let $(c_n)_{n \ge 1}$ be real numbers with $|g_n n^{-1/2}| \le \sum_{kl = n} c_k c_l$ for every $n \ge 1$ (the form that condition (C1) takes in [the bound for $J(U^*)$](../bound-for-j-u-star.md), with $c_n$ in place of its $b_n$), and let $p$ be a prime at whose powers $c$ is proportional to $\nu$: $c_{p^i} = c_1 \nu(p^i)$ for every $i \ge 0$.

**Lemma.** On the half-plane $\operatorname{Re} s > 1/2$: if $p$ is inert in $K$, then $G_p(s) = 1$; if $p$ is ramified in
$K$, then $G_p(s) = (1 + a p^{-s})(1 + b p^{-s})$ for some $a$, $b$ each equal to one of $\alpha_p$, $\beta_p$ or $0$, so that
$|a|, |b| \le \sqrt p$.

*Remark.* At a ramified prime the parameters $\alpha'_p$, $\beta'_p$ themselves need not vanish: a factor of the numerator may
cancel a factor of the denominator, as for $\alpha_p = \alpha'_p$; only the reduced form of $G_p$ is determined. The equalities
are stated on $\operatorname{Re} s > 1/2$, where the denominators of $G_p$ do not vanish by (C2).

## Proof

Compare the Dirichlet coefficients at the powers of $p$ on both sides of the Euler product. At an inert prime $\nu(p^i) = 0$ for $i \ge 1$, and at a ramified one for $i \ge 2$; so $\sum_{mn = p^k} c_m c_n = c_1^2 \sum_{i + j = k} \nu(p^i)\nu(p^j)$ vanishes for $k \ge 1$, respectively $k \ge 3$, and by (C1) so do the coefficients of $G$ at $p^k$. With $|\alpha'_p|, |\beta'_p| \le \sqrt p$ from (C2), the expansion of $G_p$ in powers of $p^{-s}$ is then a polynomial of degree $0$, respectively at most $2$, and comparing roots of the numerator and denominator gives the stated shapes after cancellation.

## Depends on

- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for (C1)
- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for (C2) and $G_p$

## Proof depends on

- [Oesterlé's Euler factors with vanishing high coefficients](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor-eq-of-euler-factor-coeff-eq.md), for the shape of $G_p$ once its coefficients vanish from degree $1$, respectively $3$, on
- [Euler product of $\zeta_K(s)/\zeta(2s)$ for a quadratic field](../dedekind-zeta-over-zeta-double-euler-product.md), for $\nu(p^i)$ at inert and ramified primes

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): the conditions (C1) and (C2) of §3 (p. 314), as used in §3.5.
