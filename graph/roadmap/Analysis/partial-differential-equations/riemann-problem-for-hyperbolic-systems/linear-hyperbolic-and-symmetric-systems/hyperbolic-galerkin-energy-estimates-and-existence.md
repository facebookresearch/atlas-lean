# Galerkin energy estimates, existence and uniqueness for second-order hyperbolic PDEs

Every second-order uniformly hyperbolic linear initial-boundary-value problem with $C^1$ coefficients and symmetric principal part, $H^1_0$ initial displacement, $L^2$ initial velocity, and $L^2$ forcing has a unique finite-energy weak solution.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $T > 0$. Under the hypotheses of the weak second-order hyperbolic formulation ($a^{ij} = a^{ji} \in C^1(\overline{U_T})$, $b^i, c \in C^1(\overline{U_T})$, uniform ellipticity $\theta > 0$), for every $f \in L^2(0, T; L^2(U))$, $g \in H^1_0(U)$, and $h \in L^2(U)$, there exists a unique weak solution $u$ with $u \in L^\infty(0, T; H^1_0(U))$, $u' \in L^\infty(0, T; L^2(U))$, and $u'' \in L^2(0, T; H^{-1}(U))$, satisfying

$$
\operatorname*{ess\,sup}_{0 \le t \le T} \bigl(\|u(t)\|_{H^1_0(U)} + \|u'(t)\|_{L^2(U)}\bigr) + \|u''\|_{L^2(0, T; H^{-1}(U))} \le C \bigl(\|f\|_{L^2(0, T; L^2(U))} + \|g\|_{H^1_0(U)} + \|h\|_{L^2(U)}\bigr),
$$

where $C > 0$ depends only on $U, T$, and the coefficients. Existence follows from Galerkin projections tested against $u_m'(t)$ and Gronwall's inequality; because $u'$ need not lie in $L^2(0, T; H^1_0(U))$, uniqueness uses the time-integrated test function $v(t) = \int_t^s u(\tau)\,d\tau$ for $0 \le t \le s$ and $v(t) = 0$ for $s < t \le T$.

## Depends on

- [Weak formulation of a second-order linear hyperbolic initial-boundary-value problem](weak-solution-of-second-order-hyperbolic-ibvp.md)

## Proof depends on

- [Weak formulation of a second-order linear hyperbolic initial-boundary-value problem](weak-solution-of-second-order-hyperbolic-ibvp.md)
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 7.2.2, Theorems 2, 3, and 4 (Energy estimates, existence and uniqueness of weak solutions), pp. 402–409.
