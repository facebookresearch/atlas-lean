# The closing inequalities of Oesterlé's proof

Let $-d$ be a [fundamental discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
with $d > 4$, let $K = \mathbb{Q}(\sqrt{-d})$, let $h = h(-d)$ be the
[Gauss class number](../../kronecker-s-class-number-sums/gauss-class-number.md), and let $Q_d^{\mathrm{réd}}$ and $a(q)$ be as in
[$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md). Let $M$, $\gamma$, $\Psi$ and
$G = \prod_p G_p$ satisfy the hypotheses of [the evaluation of $J(U)$](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md) (conditions (C2)–(C4))
and of [the bound for $J(U^*)$](../bound-for-j-u-star.md) (condition (C1)), with the path $\Delta$ and the constants
$c_1, c_2, c_3$ of the first and $c_4, c_5, c_6$ of the second. Let $U$ be
[Oesterlé's parameter](../split-primes-below-parameter.md) $(\sqrt d/2)^{1/m}$, let $V = (d/4)^{1/h}$, let $P(d)$ be the set
of primes dividing $d$ other than the largest one, and let $P_U(d) = \{p \in P(d) : p < U\}$. Then (after Oesterlé's (3.5.1)–(3.5.4))

$$1 \le \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} \le \alpha_1 \prod_{p \in P(d)} \Bigl(1 + \frac1p\Bigr), \qquad \alpha_1 = \Bigl(1 + \frac hU\Bigr) \frac{1 + V^{-1}}{1 - V^{-1}},$$

$$|G(U, 1)| \ge \alpha_2 \prod_{p \in P_U(d)} |G_p(1)|, \qquad \alpha_2 = \Bigl(\frac{1 - V^{-1/2}}{1 + V^{-1/2}}\Bigr)^2,$$

$$\operatorname{Re}\Bigl(\frac{G'(U, 1)}{G(U, 1)}\Bigr) \ge \sum_{p \in P_U(d)} \operatorname{Re}\Bigl(\frac{G_p'(1)}{G_p(1)}\Bigr) - \alpha_3, \qquad \alpha_3 = \frac{4V^{-1/2}}{1 - V^{-1}} \log V,$$

$$\sup_{s \in \Delta} \frac{|G(U, s)|}{|G(U, 1)|} \le \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2}, \qquad \alpha_4 = \frac{(1 + V^{-1/2})^2}{(1 - V^{-1/4})^4},$$

and indeed $|G(U, s)| \le \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2} |G(U, 1)|$ for every $s$ with $\operatorname{Re} s \ge 3/4$;

consequently (3.5.5)–(3.5.6)

$$|J(U^*)| \le c_5 \alpha_5 h \prod_{p \in P(d)} \Bigl(1 + \frac1p\Bigr), \qquad |J(U)| \ge |c_1| \alpha_6 \log d \prod_{p \in P_U(d)} |G_p(1)|,$$

where

$$\alpha_5 = \alpha_1 + \frac{c_4}{c_5} \frac{h}{\sqrt U}\Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4 + \frac{c_6}{c_5} \frac{h}{\sqrt d},$$

$$\alpha_6 = \alpha_2 \Bigl(1 + \Bigl(\sum_{p \in P_U(d)} \operatorname{Re}\Bigl(\frac{G_p'(1)}{G_p(1)}\Bigr) - \alpha_3 - \kappa_1 - \kappa_2 \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2}\Bigr) (\log d)^{-1}\Bigr),$$

with $\kappa_1$ real and $\kappa_2 \ge 0$ the constants, depending only on $\Psi$, $M$ and $\Delta$, of [the lower bound for $J(U)$](lower-bound-for-j.md).

Finally there are a real number $\lambda_0$ and, for $\lambda \ge \lambda_0$, a number $c_7(\lambda)$, depending on $\lambda$, $\Psi$ and
$M$ but not on $G$, $K$, $h$ or $d$, and tending to $0$ as $\lambda \to +\infty$, such that
$\alpha_6 > 0$ and $\alpha_5/\alpha_6 \le 1 + c_7(\lambda)$ whenever $\lambda \ge \lambda_0$ and $d \ge e^{\lambda h}$.

Oesterlé prints the products and sums in (3.5.2)–(3.5.4) and $\alpha_6$ over $P(d)$ (pp. 318–319); this page takes the primes of $P(d)$ below $U$, as [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md) does, $G(U, \cdot)$ being the product of the $G_p$ with $p < U$ only.
The proof gives $\lambda_0$ and $c_7(\lambda)$ explicitly.

## Proof

Under (C1) and (C2), the Euler factor $G_p$ is $1$ at every prime inert in $K$ and a polynomial in $p^{-s}$ at every
ramified prime ([the local Euler factors at inert and ramified primes](local-euler-factors-at-inert-and-ramified-primes.md)). By
[the split primes below $U$](../split-primes-below-parameter.md), at most one prime below $U$ splits in $K$, and by
[a split prime is at least $(|D|/4)^{1/h}$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md) it is at least
$V$; so below $U$ there remain the primes of $P_U(d)$ and at most one prime $\ge V$. On the half-plane $\operatorname{Re} s > 1/2$,
which contains $s = 1$, the path $\Delta$ and the line $\operatorname{Re} s = \sigma$, nothing changes if, at each inert or ramified
prime $p < U$, the parameters $(\alpha_p, \beta_p, \alpha'_p, \beta'_p)$ are replaced by $(0, 0, 0, 0)$, respectively by $(a, b, 0, 0)$
with the $a$, $b$ of the local factors: the new parameters still satisfy (C2), and the partial products $G(U, s)$ agree on
that half-plane. With these parameters the local factors below $U$ have exactly the shape assumed in (3.5.2)–(3.5.4). This gives (3.5.1)
([the sum of the inverse first coefficients](sum-of-inverse-first-coefficients.md)), (3.5.2) ([Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md), applied with $P = P_U(d)$, the primes of $P(d)$ below $U$), (3.5.3)
([its logarithmic derivative at $1$](logarithmic-derivative-at-one.md)) and (3.5.4) ([the partial Euler product on the path $\Delta$](partial-euler-product-on-the-path.md)). Then (3.5.5)
follows from [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md) and (3.5.1) ([the upper bound for $J(U^*)$](upper-bound-for-j-u-star.md)), and
(3.5.6) from [(3.2.1)–(3.2.2)](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md) and (3.5.2)–(3.5.4)
([the lower bound for $J(U)$](lower-bound-for-j.md)). Finally, as the number of elements of $P(d)$ is at most the $2$-adic valuation of $h$
([genus theory](../../genus-two-power-dvd-class-number.md)), the error terms in $\alpha_5$ and $\alpha_6$ are small uniformly in
$h$ once $d \ge e^{\lambda h}$ with $\lambda$ large ([uniform estimates](uniform-estimates-for-the-closing-constants.md)), which gives $\lambda_0$ and $c_7(\lambda)$
([the ratio of the closing constants](ratio-of-the-closing-constants.md)).

## Depends on

- [Fundamental imaginary quadratic discriminant](../../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Gauss class number of a discriminant](../../kronecker-s-class-number-sums/gauss-class-number.md)
- [$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md), for $Q_d^{\mathrm{réd}}$ and $a(q)$
- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for $U$
- [Evaluation of $J(U)$ by the residue theorem](../residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for $\Delta$, $c_1$, $c_2$, $c_3$ and $J(U)$
- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for (C1), $c_4$, $c_5$, $c_6$ and $J(U^*)$
- [The lower bound for $J(U)$](lower-bound-for-j.md), for $\kappa_1$ and $\kappa_2$

## Proof depends on

- [The local Euler factors at inert and ramified primes](local-euler-factors-at-inert-and-ramified-primes.md)
- [The split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for the primes below $U$
- [A split prime is at least `(|D|/4)^{1/h}`](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md), for the split prime below $U$ being at least $V$
- [The sum of the inverse first coefficients](sum-of-inverse-first-coefficients.md), for (3.5.1)
- [Oesterlé's (3.5.2)](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/norm-partial-euler-one-ge.md), for (3.5.2), applied with $P = P_U(d)$
- [The logarithmic derivative at $1$ of the partial Euler product](logarithmic-derivative-at-one.md), for (3.5.3)
- [The partial Euler product on the path $\Delta$](partial-euler-product-on-the-path.md), for (3.5.4)
- [The upper bound for $J(U^*)$](upper-bound-for-j-u-star.md), for (3.5.5)
- [The lower bound for $J(U)$](lower-bound-for-j.md), for (3.5.6)
- [Uniform estimates for the closing constants](uniform-estimates-for-the-closing-constants.md)
- [The ratio of the closing constants](ratio-of-the-closing-constants.md), for $\lambda_0$ and $c_7(\lambda)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, $V$, $P(d)$ and (3.5.1)–(3.5.5) (p. 318), $\alpha_5$, (3.5.6), $\alpha_6$, $\lambda_0$ and $c_7(\lambda)$ (p. 319), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
