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
- [Sobolev space $H^1_0(U)$](../../../elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Smooth bounded domain](../is-smooth-bounded-domain.md)

## Proof depends on

- [Galerkin energy estimates, existence and uniqueness for linear parabolic PDEs](parabolic-galerkin-energy-estimates-and-existence.md)
- [Gronwall inequality in integral form](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Boundary $H^2$ regularity for divergence-form elliptic Dirichlet problems](../../../elliptic-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/boundary-h2-regularity-for-elliptic-dirichlet.md): the global $H^2(U)$ estimate for weak Dirichlet solutions with $L^2(U)$ forcing.

## Expansion

Remaining prerequisites for the homogeneous Dirichlet problem:

- Galerkin solutions $u_m$ with $u_m(0)\to g$ in $H^1_0(U)$ and a subsequence converging weakly to $u$ in $L^2(0,T;H^1_0(U))$ with derivatives converging weakly to $u'$ in $L^2(0,T;H^{-1}(U))$.
- Bounds on $u_m$ in $L^\infty(0,T;H^1_0(U))$ and on $u_m'$ in $L^2(0,T;L^2(U))$ in terms of the data, independent of $m$.
- Stability of both bounds under the indicated weak convergences.
- $C^2$ boundary charts for a domain given by a smooth defining function with nonvanishing boundary gradient.
- The weak elliptic equation $Lu(t)=f(t)-u'(t)$ for all spatial test functions on a common set of times of full measure.
- A strongly measurable $H^2(U)$-valued representative and an $L^2(0,T;H^2(U))$ estimate for families of weak elliptic Dirichlet solutions whose values and right-hand sides belong to $L^2(0,T;L^2(U))$.

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.1.3, Theorem 5 (Improved regularity), pp. 381–386 (not read; unverified).
