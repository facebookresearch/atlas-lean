# Natural conditions for two fourth-order actions with tied endpoint traces

Let $u$ be real and $C^4$ on $[0,1]$. Stationary means that the first derivative of the functional at $u$ along each $C^4$ variation preserving the prescribed traces is zero. In the following two cases the interior equation and the two natural boundary conditions, together with the prescribed traces, are necessary and sufficient for stationarity.

**Periodic values and slopes.** For continuous real $f$, consider $\int_0^1((u'')^2+(u')^2+2fu)\,dx-u(1)^2$, subject to $u(0)=u(1)$ and $u'(0)=u'(1)$. The equation and natural conditions are

$$
u^{(4)}-u''+f=0,\qquad u''(1)=u''(0),\qquad u^{\prime\prime\prime}(0)-u^{\prime\prime\prime}(1)=u(1).
$$

**Opposite values and equal slopes.** Consider $\int_0^1((u'')^2-2(u')^2+u^2)\,dx+2u(1)$, subject to $u(0)=-u(1)$ and $u'(0)=u'(1)$. In this case they are

$$
u^{(4)}+2u''+u=0,\qquad u''(1)=u''(0),\qquad u^{\prime\prime\prime}(1)+u^{\prime\prime\prime}(0)+4u'(0)=1.
$$

The sign change in the second prescribed value trace does not apply to the derivative trace.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): all endpoint derivatives are one-sided traces on the closed interval.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): expand the functional at $u+\varepsilon h$ and take half the linear coefficient. Two integrations by parts give the interior integral $\int_0^1 Lh\,dx$, with $L$ the displayed left-hand side in the corresponding case. The remaining terms are $[u^{\prime\prime}h^\prime+(u^\prime-u^{\prime\prime\prime})h]_0^1-u(1)h(1)$ in case 1, and $[u^{\prime\prime}h^\prime+(-2u^\prime-u^{\prime\prime\prime})h]_0^1+h(1)$ in case 2. Interior variations force $L=0$: if the continuous function $L$ were nonzero at an interior point, choose an interior interval $[a,b]$ on which it has a strict sign and take $h=(x-a)^5(b-x)^5$ there and zero elsewhere. This $C^4$ test would give a nonzero integral.
- [Hermite interpolant in Lagrange form](../../numerical-analysis/polynomial-and-spline-interpolation/eval-hermite-interpolant.md): the endpoint variations $h(1)=v$ and $h^\prime(1)=w$ are independent. Indeed a cubic can realize any two endpoint values and any two endpoint slopes: the map from polynomials of degree at most three to these four data is injective (a polynomial in the kernel would have double zeros at both ends) and the dimensions agree. Take $h(0)=v$ in case 1 or $h(0)=-v$ in case 2, always with $h^\prime(0)=w$. The coefficient of $w$ in both boundary forms is $u^{\prime\prime}(1)-u^{\prime\prime}(0)$. The coefficient of $v$ in case 1 is $u^{\prime\prime\prime}(0)-u^{\prime\prime\prime}(1)-u(1)$; in case 2 it is $1-4u^\prime(0)-u^{\prime\prime\prime}(1)-u^{\prime\prime\prime}(0)$. Both coefficients must vanish. Conversely the stated equations and trace conditions cancel all terms for every admissible $h$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=339), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 10, Problems 16 and 17, printed p. 329. Determining the equations and boundary conditions is posed as an exercise in each problem. The higher-derivative first variation is discussed in §10.2.5, (10.2.16)–(10.2.18), pp. 305–306.
