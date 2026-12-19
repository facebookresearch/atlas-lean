# Speed-three wave data and the moving wall trace

Consider the wave equation $u_{tt}=9u_{xx}$ on $x>-t$, with $u(x,0)=4\cos x$ and $u_t(x,0)=18\sin x$ for $x>0$. On the moving line $x=-t$ impose $u_x(-t,t)=0$. In the representation $u(x,t)=F(x+3t)+G(x-3t)$ the positive-argument profiles may be normalized as $F(s)=-\cos s$ and $G(s)=5\cos s$ for $s>0$. The derivative condition on the moving line becomes

$$F'(2t)+G'(-4t)=0.$$

Thus the two profile arguments on the wall have opposite signs for nonzero $t$.

## Depends on

- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the spatial derivative to the two characteristic profiles before evaluating it on the moving boundary.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=82), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.1, worked Example 2.6.6, (2.6.21)–(2.6.27), p. 72; §2.3.2, characteristic representation (2.3.7), p. 46.
