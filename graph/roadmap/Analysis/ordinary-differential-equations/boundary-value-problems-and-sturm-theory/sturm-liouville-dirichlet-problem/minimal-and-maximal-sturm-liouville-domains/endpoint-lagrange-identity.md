# Endpoint Lagrange identity on the maximal Sturm–Liouville domain

Let $I=(a,b)$ be a nonempty open interval in $\mathbb R$, possibly unbounded. Let $p,q,r$ be real measurable coefficients with $p,r>0$ almost everywhere and with $1/p,q,r$ Lebesgue integrable on every compact subinterval of $I$. Set $H=L^2(I,r\,dx;\mathbb C)$ and let $D_{\max}$ consist of the $u\in H$ for which $u$ and $u^{[1]}=pu'$ have representatives that are absolutely continuous on every compact subinterval and $\tau u=r^{-1}(-(u^{[1]})'+qu)$ belongs to $H$. For $f,g\in D_{\max}$, evaluate $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$ using these representatives. The one-sided limits $W_a(f,g)=\lim_{x\downarrow a}W_x(f,g)$ and $W_b(f,g)=\lim_{x\uparrow b}W_x(f,g)$ exist in $\mathbb C$, including when an endpoint is infinite, and the absolutely convergent integral satisfies

$$\int_a^b \bigl((\tau f)g-f(\tau g)\bigr)r\,dx=W_b(f,g)-W_a(f,g).$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Interior Lagrange identity for a Sturm–Liouville expression](interior-lagrange-identity.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §9.1, equations (9.3), (9.5), and (9.7), p. 218.
