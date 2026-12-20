# The expected total substitutional load solves a boundary-value problem

Let $s > 0$ and $h$ be real numbers, $N_e > 0$ and $S = N_e s$, and let $F$ be the [expected total substitutional load](substitutional-load-of-a-gene-substitution.md) of the diffusion with mean change $M(p) = sp(1 - p)\bigl(h + (1 - 2h)p\bigr)$ and variance of change $V(p) = p(1 - p)/(2N_e)$ per generation. Then $F$ is twice differentiable on $(0, 1)$, satisfies

$$\frac{V(p)}{2}\, F''(p) + M(p)\, F'(p) + s(1 - p)\bigl(1 + (1 - 2h)p\bigr) = 0 \qquad (0 < p < 1),$$

that is, $F''(p) + 4S\bigl(h + (1 - 2h)p\bigr)F'(p) + 4S\bigl(1/p + 1 - 2h\bigr) = 0$, and $F(0) = F(1) = 0$. Explicitly, with $G(x) = e^{-2S(2hx + (1 - 2h)x^2)}$ and the fixation probability $u(p) = \int_0^p G(x)\, dx \big/ \int_0^1 G(x)\, dx$, for $0 \le p \le 1$

$$F(p) = 4S\bigl(1 - u(p)\bigr)\int_0^1 \Bigl(\frac1x + 1 - 2h\Bigr)\frac{1}{G(x)}\int_0^x G(\lambda)\, d\lambda\, dx - 4S\int_p^1 \Bigl(\frac1x + 1 - 2h\Bigr)\frac{1}{G(x)}\int_p^x G(\lambda)\, d\lambda\, dx,$$

where both outer integrals are finite.

## Proof sketch

Kimura and Maruyama's argument (§3, pp. 106–107). The density $\phi(p, x; t)$ satisfies the Kolmogorov backward equation $\partial_t \phi = \tfrac12 V(p)\, \partial_p^2 \phi + M(p)\, \partial_p \phi$. Multiply it by $\ell(x) = s(1 - x)\bigl(1 + (1 - 2h)x\bigr)$, integrate over $0 < x < 1$ and then over $t$ from $0$ to $\infty$. The right side gives $\tfrac12 V F'' + M F'$. The left side gives $\int_0^1 \ell(x)\phi(p, x; \infty)\, dx - \int_0^1 \ell(x)\phi(p, x; 0)\, dx = -\ell(p)$, because the boundaries are absorbing, so that $\phi(p, x; \infty) = 0$ on $(0, 1)$, and $\phi(p, x; 0) = \delta(x - p)$. Multiplying by $4N_e/(p(1 - p))$ gives the second form of the equation. The boundary values hold because $\phi(p, x; t) = 0$ for $0 < x < 1$ when $p = 0$ or $p = 1$. Integrating the equation twice and using the boundary values gives the formula for $F$, with $G$ the reciprocal of the integrating factor of the first-order part.

## Remarks

The source's claims beyond the statement above. For a haploid population the equation is $F'' + 2SF' + 2S/p = 0$ with $F(0) = F(1) = 0$ (§2, (2.8)–(2.10), p. 103), and its solution is

$$F(p) = \bigl(1 - u(p)\bigr)\int_0^{2Sp}\frac{e^y - 1}{y}\, dy - u(p)\, e^{-2S}\int_{2Sp}^{2S}\frac{e^y}{y}\, dy + u(p)\ln\frac1p$$

with $u(p) = (1 - e^{-2Sp})/(1 - e^{-2S})$ (p. 104).

At (3.7) the source prints $F(0) = F(1) = 1$. This page reads it as a misprint for $F(0) = F(1) = 0$: the reason the source gives for (3.7) on p. 107, that $\phi(p, x; t) = 0$ for $0 < x < 1$ when $p = 0$ or $p = 1$, gives $0$ by the definition of $F$, as do the haploid conditions (2.10) on p. 103 and the printed solution (3.8) at $p = 0$ and $p = 1$.

Other pages state related results: the [Green function and occupation times of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md) express expected path integrals before absorption through the [Dirichlet Green's function](../../selection-duality-and-general-one-dimensional-di/green-function.md), and [Green's representation for a regular diffusion](../../selection-duality-and-general-one-dimensional-di/diffusion-generator-integral-green-funct.md) states that such a Green potential solves the corresponding equation.

## Depends on

- [Expected total substitutional load and load for one gene substitution](substitutional-load-of-a-gene-substitution.md)
- [Scale-function ratio with dominance](../../selection-duality-and-general-one-dimensional-di/fixation-prob-dominance.md)

## Proof depends on

- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Dirichlet Green's function of a one-dimensional diffusion](../../selection-duality-and-general-one-dimensional-di/green-function.md)
- [Green's representation for a regular diffusion](../../selection-duality-and-general-one-dimensional-di/diffusion-generator-integral-green-funct.md)

## Sources

- M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity* 24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>: §3, (3.1) and (3.3)–(3.9), pp. 106–107; for the haploid case §2, (2.2) and (2.6)–(2.10) and the formula for $F$ before (2.11), pp. 102–104.
