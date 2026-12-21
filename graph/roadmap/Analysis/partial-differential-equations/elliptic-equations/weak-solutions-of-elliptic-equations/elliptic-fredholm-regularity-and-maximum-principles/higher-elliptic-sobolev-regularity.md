# Higher interior and boundary Sobolev regularity for elliptic equations

Higher smoothness of the coefficients, forcing term, and boundary upgrades weak solutions of a uniformly elliptic equation to $H^{m+2}$ regularity and, for $C^\infty$ data, to classical smoothness.

Let $m \ge 0$ be an integer, let $U \subseteq \mathbb{R}^n$ be a bounded open set, and let $L$ be uniformly elliptic in divergence form with symmetric principal coefficients.

1. (**Interior regularity**) If $a^{ij}, b^i, c \in C^{m+1}(U)$ and $f \in H^m(U)$, then any weak solution $u \in H^1(U)$ of $Lu = f$ lies in $H^{m+2}_{\mathrm{loc}}(U)$, and for every $V \subset\subset U$,

$$
\|u\|_{H^{m+2}(V)} \le C(m, V, U, L) \bigl(\|f\|_{H^m(U)} + \|u\|_{L^2(U)}\bigr).
$$

2. (**Global regularity**) If $\partial U$ is $C^{m+2}$, $a^{ij}, b^i, c \in C^{m+1}(\overline{U})$, and $f \in H^m(U)$, then any weak solution $u \in H^1_0(U)$ of $Lu = f$ lies in $H^{m+2}(U)$ with

$$
\|u\|_{H^{m+2}(U)} \le C(m, U, L) \bigl(\|f\|_{H^m(U)} + \|u\|_{L^2(U)}\bigr).
$$

Consequently, if $a^{ij}, b^i, c, f \in C^\infty(U)$ (respectively $C^\infty(\overline{U})$ with $\partial U$ smooth), then $u \in C^\infty(U)$ (respectively $C^\infty(\overline{U})$) by induction on $m$ and the Morrey Sobolev embedding.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [C^k and C^{k,α} boundary regularity of open sets in ℝⁿ](../../../../function-spaces/sobolev-spaces-and-variational-foundations/ck-and-holder-boundary-regularity-on-rn.md)

## Proof depends on

- [Interior $H^2$ regularity](../interior-h2-regularity.md)
- [Boundary H² regularity for divergence-form elliptic Dirichlet problems](boundary-h2-regularity-for-elliptic-dirichlet.md)
- [Sobolev embedding theorem (Morrey regime)](../../../../function-spaces/sobolev-embedding-theorem/sobolev-embedding.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.3.1, Theorems 2 and 3 (Higher interior regularity and infinite differentiability), pp. 332–334, and Section 6.3.2, Theorems 5 and 6, pp. 341–342.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.4, Theorem 8.13, p. 187.
