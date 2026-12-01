# Values and Euler product of $|\mu| \star \chi_D$

Let $D$ be a fundamental discriminant, let $\chi_D(n) = (D/n)$ be the Kronecker symbol, and let $\nu_D = |\mu| \star \chi_D$ be the
Dirichlet convolution of the absolute value of the Möbius function with $\chi_D$. Then $\nu_D$ is multiplicative; for every prime
$p$ and $k \ge 1$,

$$\nu_D(p^k) = \chi_D(p)^{k-1}\bigl(1 + \chi_D(p)\bigr);$$

every $\nu_D(n)$ is a nonnegative integer; and for $\operatorname{Re} s > 1$ the Euler product

$$\prod_p \frac{1 + p^{-s}}{1 - \chi_D(p)\, p^{-s}}$$

converges, to the L-series $\sum_{n \ge 1} \nu_D(n)\, n^{-s}$.

Here $\chi_D$ is the Kronecker symbol `MetaMathlibExt.kroneckerSym D`, $\nu_D$ is `MetaMathlibExt.AbsMoebiusKronecker.nu D`, and the
product, over `Nat.Primes`, is stated with `HasProd`. For $D \ne 1$ and $K = \mathbb{Q}(\sqrt D)$, the factorization
$\zeta_K = \zeta \cdot L(s, \chi_D)$ makes the product $\zeta_K(s)/\zeta(2s)$ (Oesterlé's (1.3.2), stated there for imaginary $K$), so that
$\nu_D(n)$ is the coefficient Oesterlé writes $\nu_n$; that identification is not part of this statement. For $D = 1$, $\chi_1 = 1$ and
the product is $\zeta(s)^2/\zeta(2s)$.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.2) and §1.4 b) (p. 312), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
