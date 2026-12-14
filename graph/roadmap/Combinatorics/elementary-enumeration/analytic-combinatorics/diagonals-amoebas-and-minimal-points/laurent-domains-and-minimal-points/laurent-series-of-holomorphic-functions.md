# Laurent representation over a convex logarithmic base

Let $U\subseteq\mathbb R^n$ be nonempty, open and [convex](../../../../../Geometry/convex-geometry/convex-set.md), with $n\ge 1$, and let $g$ be holomorphic on $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). There is exactly one family $(b_k)_{k\in\mathbb Z^n}$ of complex numbers such that the Laurent series $\sum_{k\in\mathbb Z^n}b_kz^k$ [converges normally](../../../../../Analysis/sequences-and-series/convergence/normal-convergence-of-series-of-functions/converges-normally-on.md) on every compact subset $K$ of $\ell^{-1}(U)$, that is $\sum_{k\in\mathbb Z^n}\sup_{z\in K}|b_kz^k|<\infty$, and has sum $g(z)$ at every $z\in\ell^{-1}(U)$. For every $m\in\mathbb Z^n$ and every $x\in U$,

$$b_m=\frac{1}{(2\pi i)^n}\int_{T_x}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n,$$

the iterated circle integral over the fibre $T_x$ with every coordinate circle traversed once counterclockwise.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Normal convergence of a series of functions on a set](../../../../../Analysis/sequences-and-series/convergence/normal-convergence-of-series-of-functions/converges-normally-on.md)

## Proof depends on

- [Cauchy integrals over log-modulus fibres do not depend on the fibre](fibre-integrals-independent-of-the-fibre.md)
- [Exponential decay of the Laurent coefficients over a compact base](exponential-bound-for-fibre-coefficients.md)
- [Cauchy integral formula on a polyannulus](cauchy-formula-on-a-polyannulus.md)
- [Laurent coefficients from a log-modulus fibre](laurent-coefficients-on-a-fibre.md)

## Proof outline

Define $b_m$ by the integral over a fibre $T_x$; it does not depend on $x\in U$. A compact subset of $\ell^{-1}(U)$ lies in $\ell^{-1}(K)$ for the compact set $K$ of its log-moduli, and there the exponential bound gives $\sum_m\sup|b_mz^m|\le C\sum_m e^{-\varepsilon|m|}<\infty$. For a box $\prod_j[\log\alpha_j,\log\beta_j]\subseteq U$ with nonempty interior, the Cauchy formula on the polyannulus with centre $0$, inner radius $\alpha$ and outer radius $\beta$ represents $g$ on that polyannulus; expanding each kernel $1/(z_j-w_j)$ in powers of $w_j/z_j$ on the outer circle and of $z_j/w_j$ on the inner circle gives $g(w)=\sum_m b_mw^m$ there. These polyannuli cover $\ell^{-1}(U)$. For uniqueness, a normally convergent series with sum $g$ converges absolutely on every fibre, so its coefficients are the fibre integrals above.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, Theorem 6.4(3) and the definition of $L_D(z)$ before Definition 6.3, printed pp. 152–153; the proof of Theorem 6.4(3), printed pp. 156–157, with Proposition 6.9 (uniqueness of expansion), printed p. 156. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
