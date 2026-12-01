# The conditions of Théorème 2 give the hypotheses of its proof

Let $M > 0$, $\gamma(s) = M^s \Gamma(s)^2$, let $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$, let $-d$ be a
[fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md) with $d > 4$, $\chi = \left(\frac{-d}{\cdot}\right)$, $\zeta_K(s) = \zeta(s) L(s, \chi)$, and let
$G(s) = \sum_{n \ge 1} g_n n^{-s}$ satisfy Oesterlé's conditions:

- **(C1)** $\Psi(s) \ll \zeta(2s - 1)^2$ and $G(s) \ll (\zeta_K(s - \frac12)/\zeta(2s - 1))^2$, where $A \ll B$ means that each coefficient of $A$ is at most,
  in absolute value, the corresponding coefficient of $B$;
- **(C2)** $G = \prod_p G_p$ with $G_p(s) = \frac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$ and $|\alpha_p|, |\beta_p|, |\alpha'_p|, |\beta'_p| \le \sqrt p$;
- **(C3)** $d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function, of rapid decay at infinity in vertical strips, invariant
  under $s \mapsto 2 - s$, with a zero of order at least $3$ at $s = 1$;
- **(C4)** $\Psi$ extends holomorphically to a neighbourhood of $\{\operatorname{Re} s \ge 1\}$, has a simple zero at $s = 1$, and $\gamma \Psi$ is of
  rapid decay at infinity in the vertical strips of that half-plane.

Let
$Q_d^{\mathrm{réd}}$, $a(q)$ and the coefficients $b_n$ of $B(s)$ be as in [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), and $z_n$ the
coefficients of $\zeta(2s)^2$. Then:

1. (C1) in coefficient form: for every $n \ge 1$, $|\psi_n n^{-1/2}| \le z_n$ and $|g_n n^{-1/2}| \le \sum_{kl = n} b_k b_l$;
2. $|Q_d^{\mathrm{réd}}| = h(-d)$, the [Gauss class number](../../kronecker-s-class-number-sums/gauss-class-number.md);
3. for each prime $p$, $G_p$ is the [Euler factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md) with the parameters $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ of (C2), all of
   absolute value at most $\sqrt p$, and $\prod_p G_p(s)$ converges to $G(s)$ for $\operatorname{Re} s > 3/2$;
4. $F(s) = d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function which is [of rapid decay in vertical strips](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md), satisfies
   $F(2 - s) = F(s)$, and is $(s - 1)^3 F_1(s)$ with $F_1$ entire;
5. $\Psi$ is holomorphic on an open set $V \supseteq \{\operatorname{Re} s \ge 1\}$, $\gamma \Psi$ is of rapid decay in the vertical strips of
   $\{\operatorname{Re} s \ge 1\}$, $\Psi(s) = (s - 1) \Psi_1(s)$ on $V$ with $\Psi_1$ holomorphic and $\Psi_1(1) \ne 0$, and there are $0 < \eta \le 1/4$ and
   $\eta' > 0$ with $\Psi$ holomorphic on a neighbourhood of the closed region between $\operatorname{Re} s = \sigma$ and the path $\Delta$ of
   [the evaluation of $J(U)$](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for every $\sigma > 3/2$; in particular $c_1 = M \Psi_1(1) \ne 0$.

So $M$, $\Psi$, $G$ satisfy the hypotheses of [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md) (3 and 4), of [the evaluation of
$J(U)$](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md) (5) and of [the bound for $J(U^*)$](../bound-for-j-u-star.md) (1), with $h = h(-d)$ (2).

The argument. For 1, the coefficients of $A(s - \frac12)$ are $a_n n^{1/2}$, so (C1) says
$|\psi_n| n^{-1/2} \le z_n$ and $|g_n| n^{-1/2}$ is at most the $n$-th coefficient of $(\zeta_K(s)/\zeta(2s))^2$, which is
$\sum_{kl = n} b_k b_l$ by (1.3.2) ([$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md)). Item 2 is
[the reduced forms of a fundamental discriminant number its class number](../reduced-forms-fundamental-discriminant-card.md). Item 3 is (C2) with
the absolute convergence of (C1). Item 4 is (C3): an entire function with a zero of order at least $3$ at $1$ is $(s - 1)^3$ times an
entire function. In 5, the factorization and $\Psi_1(1) \ne 0$ are the simple zero of (C4); $\eta$ and $\eta'$ exist because $V$ is
open and contains the closed half-plane, so it contains a closed rectangle $[1 - \eta, \sigma] \times [-\eta', \eta']$ and the region
is the union of that rectangle and part of $\{\operatorname{Re} s \ge 1\}$; and $c_1 = \gamma(1) \Psi_1(1) = M \Psi_1(1)$.

## Depends on

- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for $Q_d^{\mathrm{réd}}$, $a(q)$ and $b_n$
- [Euler Factor](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md)
- [Rapid Decay In Strips](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md)
- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for the path $\Delta$

## Proof depends on

- [$\zeta_K(s)$ and $\zeta_K(s)/\zeta(2s)$ as sums over reduced forms](../zeta-over-zeta-double-reduced-forms.md), for (1.3.2) in 1
- [The reduced forms of a fundamental discriminant number its class number](../reduced-forms-fundamental-discriminant-card.md), for 2

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3, conditions (C1)–(C4) (p. 314), and their use in §§3.1–3.4 (pp. 314–318), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
