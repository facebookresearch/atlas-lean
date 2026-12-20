# Characteristic profiles determined by initial data for a half-line wave

Let $c>0$, and consider the classical wave equation $u_{tt}=c^2u_{xx}$ for $x>0$, $t>0$, with initial displacement $g(x)=u(x,0)$ and velocity $h(x)=u_t(x,0)$. In the representation $u(x,t)=F(x+ct)+G(x-ct)$, choose the constants in the profiles so that $F(0)=G(0)$, using the initial traces at zero. Then for $s>0$,

$$
 F(s)=\frac{g(s)}{2}+\frac{1}{2c}\int_0^s h(y)\,dy,\qquad
 G(s)=\frac{g(s)}{2}-\frac{1}{2c}\int_0^s h(y)\,dy.
$$

Both arguments of the profiles are positive for $x>ct$. In the region $0<x<ct$, the argument of $G$ is negative, and these initial data do not determine that part of $G$.

Throughout, $u$ is $C^2$ in the open quadrant, and $u,u_x,u_t$ extend continuously to its closure. Initial and boundary data are traces in this sense; this includes the finite corner values used to normalize the profiles.

## Depends on

- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule in the characteristic coordinates $x+ct$ and $x-ct$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): in the coordinates $\xi=x+ct$, $\eta=x-ct$, the pure second derivatives cancel in $u_{tt}-c^2u_{xx}$; the mixed derivatives agree and add to give $-4c^2u_{\xi\eta}$ (Ivrii, Proposition 2.4.1, (2.4.2), p. 53).
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a zero derivative along a characteristic coordinate means constancy in that coordinate.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate the initial velocity, which is $c(F'-G')$ on the positive half-line.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=77), University of Toronto APM346 textbook, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, (2.6.1)–(2.6.7) and the discussion after (2.6.7), pp. 67–68; §2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.4), pp. 53–54.
