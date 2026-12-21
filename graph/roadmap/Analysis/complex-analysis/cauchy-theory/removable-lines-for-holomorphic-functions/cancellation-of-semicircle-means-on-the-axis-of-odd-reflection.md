# Cancellation of semicircle means on the axis of odd reflection

Let $U\subset\mathbb C$ be a domain invariant under complex conjugation. Let $u$ be real and continuous on $U\cap\{\operatorname{Im}z\ge 0\}$, harmonic on $U\cap\{\operatorname{Im}z>0\}$ and zero on $U\cap\mathbb R$. Define $F=u$ on the closed upper side in $U$ and $F(z)=-u(\bar z)$ on the lower side. For $x\in U\cap\mathbb R$ and $r>0$ with $\overline D_r(x)\subset U$, the two semicircle integrals cancel:

$$\int_{-\pi}^0 F(x+r e^{i\theta})\,d\theta
=-\int_0^\pi u(x+r e^{i\theta})\,d\theta.$$

Consequently the angular mean of $F$ on that circle is $0=F(x)$. This verifies the circle-mean identity at the points on the reflection axis; it does not use harmonicity of $F$ there. The integrals are with respect to angle, not complex contour integrals.

## Depends on

- [Real axis](real-axis.md): conjugation fixes each center $x$ and exchanges the upper and lower semicircles.
- [Is Harmonic On](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity of the given function is assumed only on the open upper side, as in the reflection theorem.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the boundary values and their odd reflections agree on the real axis, where both are zero.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the angular parameter increases on each interval; the mean is the integral over the full interval divided by $2\pi$.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): for $0\le t\le\pi$ the lower value is $F(x+r e^{-it})=-u(x+r e^{it})$, since conjugation reverses the angle but not the real center. The equality also holds at both endpoints by the zero trace. Reflection $t\mapsto-t$ carries the angular measure of $[0,\pi]$ to that of $[-\pi,0]$ with absolute Jacobian one. Apply the change of variables to the positive and negative parts of the continuous angular data and subtract. The minus sign is from odd reflection, not the Jacobian.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): split the full integral using the two half-interval indicators; their overlap at $0$ has measure zero. The upper integral is the negative of the lower one, so their sum vanishes. Dividing by $2\pi$ gives the value at the center.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=186), v1.10 (November 5, 2026), §7.3.2, proof of Theorem 7.3.3, printed p. 186, specifically the split circle integral for a center on the real line. The proof then invokes the separate mean-value characterization in Theorem 7.2.5, p. 177.
