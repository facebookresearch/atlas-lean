# Improved H² spatial and H¹ temporal regularity for linear parabolic equations

For a time-independent uniformly parabolic operator with smooth coefficients on a smooth bounded domain, $H^1_0$ initial data and $L^2$ forcing yield a strong solution in $L^2(0, T; H^2(U)) \cap H^1(0, T; L^2(U))$.

Let $U \subseteq \mathbb{R}^n$ be a smooth bounded domain and let $T > 0$. Suppose the coefficients of $L$ are independent of $t$, with symmetric principal coefficients $a^{ij} = a^{ji} \in C^\infty(\overline{U})$, lower-order coefficients $b^i, c \in C^\infty(\overline{U})$, and uniform ellipticity $\sum_{i,j} a^{ij}(x)\xi_i\xi_j \ge \theta |\xi|^2$ on $U$ ($\theta > 0$). If $g \in H^1_0(U)$ and $f \in L^2(0, T; L^2(U))$, then the unique weak solution $u$ of $u_t + Lu = f$, $u(0) = g$ satisfies

$$
u \in L^\infty(0, T; H^1_0(U)) \cap L^2(0, T; H^2(U)), \qquad u' \in L^2(0, T; L^2(U)),
$$

and there exists $C = C(U, T, \theta, a^{ij}, b^i, c) > 0$ such that

$$
\operatorname*{ess\,sup}_{0 \le t \le T} \|u(t)\|_{H^1_0(U)} + \|u\|_{L^2(0, T; H^2(U))} + \|u'\|_{L^2(0, T; L^2(U))} \le C \bigl(\|f\|_{L^2(0, T; L^2(U))} + \|g\|_{H^1_0(U)}\bigr).
$$

## Depends on

- [Weak formulation of a second-order linear parabolic initial-boundary-value problem](weak-formulation-of-linear-parabolic-ibvp.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Smooth bounded domain](../is-smooth-bounded-domain.md)

## Proof depends on

- [Galerkin energy estimates, existence and uniqueness for linear parabolic PDEs](parabolic-galerkin-energy-estimates-and-existence.md)
- [Gronwall inequality in integral form](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A complete decomposition requires separate pages for: (1) global elliptic $H^2(U)$ boundary regularity on smooth (or $C^2$) domains ($\|u\|_{H^2(U)} \le C(\|Lu\|_{L^2(U)} + \|u\|_{L^2(U)})$ for $u \in H^1_0(U)$); (2) testing the Galerkin ODE system against $u_m'(t)$ using symmetry of $a^{ij}$ and Gronwall's inequality to bound $\|u_m'\|_{L^2(U_T)}$ and $\sup_t \|Du_m(t)\|_{L^2(U)}$ uniformly in $m$; and (3) applying global elliptic $H^2$ boundary regularity at almost every time $t$ to $Lu(t) = f(t) - u'(t) \in L^2(U)$.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.3, Theorem 5 (Improved regularity), pp. 381–386.
