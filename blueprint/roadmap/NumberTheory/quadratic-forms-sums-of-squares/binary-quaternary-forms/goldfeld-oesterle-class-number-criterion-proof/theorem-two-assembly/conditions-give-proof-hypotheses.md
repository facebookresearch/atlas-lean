# The conditions of Théorème 2 give the hypotheses of its proof

Let $M$ be a real number, $\gamma(s) = M^s \Gamma(s)^2$, and let $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$ satisfy Oesterlé's conditions:

- **(C1)** for $\Psi$: $\Psi(s) \ll \zeta(2s - 1)^2$, that is $|\psi_n| \le \sqrt n \, z_n$ for every $n \ge 1$, where $z_n$ are the
  coefficients of $\zeta(2s)^2$ and $A \ll B$ means that each coefficient of $A$ is at most, in absolute value, the corresponding
  coefficient of $B$;
- **(C4)** $\Psi$ extends to a function holomorphic on an open set $V \supseteq \{\operatorname{Re} s \ge 1\}$, $\gamma \Psi$ is
  [of rapid decay](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md) in the vertical strips of
  $\{\operatorname{Re} s \ge 1\}$, and $\Psi$ has a simple zero at $s = 1$.

Then:

1. $|\psi_n n^{-1/2}| \le z_n$ for every $n \ge 1$, and $\Psi$ converges absolutely for $\operatorname{Re} s > 1$;
2. $\Psi(s) = (s - 1) \Psi_1(s)$ on $V$ with $\Psi_1$ holomorphic on $V$ and $\Psi_1(1) \ne 0$, and for every $\sigma > 3/2$ there are
   $0 < \eta \le 1/4$ and $\eta' > 0$ with $[1 - \eta, \sigma] \times [-\eta', \eta'] \subseteq V$.

Let moreover $-d$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md) with $d > 4$,
$\chi = \left(\frac{-d}{\cdot}\right)$, $\zeta_K(s) = \zeta(s) L(s, \chi)$ and $\nu(n) = \sum_{e \mid n} |\mu(e)| \chi(n/e)$ the coefficients of
$\zeta_K(s)/\zeta(2s)$; let $G(s) = \sum_{n \ge 1} g_n n^{-s}$ satisfy

- **(C1)** for $G$: $G(s) \ll (\zeta_K(s - \frac12)/\zeta(2s - 1))^2$, that is $|g_n| \le \sqrt n \, (\nu * \nu)(n)$ for every $n \ge 1$,
  where $*$ is Dirichlet convolution;

let $F$ be an entire function with a zero of order at least $3$ at $s = 1$, as in **(C3)**; and let $Q_d^{\mathrm{réd}}$ and the
coefficients $b_n$ of $B(s)$ be as in [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md). Then:

3. $G$ converges absolutely for $\operatorname{Re} s > 3/2$, and $|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$ for every $n \ge 1$;
4. $|Q_d^{\mathrm{réd}}| = h(-d)$, the [Gauss class number](../../kronecker-s-class-number-sums/gauss-class-number.md);
5. $F(s) = (s - 1)^3 F_1(s)$ with $F_1$ entire.

The argument. For 1 and 3, the coefficients of $A(s - \frac12)$ are $a_n n^{1/2}$, so (C1) gives the bounds, with
$\sum_{kl = n} b_k b_l = (\nu * \nu)(n)$ by (1.3.2) ([$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md)),
and absolute convergence follows by comparison. Item 4 is
[the reduced forms of a fundamental discriminant number its class number](../reduced-forms-fundamental-discriminant-card.md). In 2, the
factorization and $\Psi_1(1) \ne 0$ are the simple zero of (C4), and $\eta$, $\eta'$ exist because $V$ is open and contains the closed
half-plane. For 5, an entire function with a zero of order at least $3$ at $1$ is $(s - 1)^3$ times an entire function.

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1)–(C4) (p. 314), and their use in §§3.1–3.4 (pp. 314–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
