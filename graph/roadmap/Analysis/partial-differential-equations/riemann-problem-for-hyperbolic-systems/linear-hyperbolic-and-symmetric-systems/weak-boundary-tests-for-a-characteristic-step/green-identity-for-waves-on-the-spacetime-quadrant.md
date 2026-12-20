# Green identity for waves on the space-time quadrant

Set $Q=\{(x,t):x>0,\ t>0\}$ and $L=\partial_t^2-\partial_x^2$. Let $u,v$ be smooth up to the faces and their common corner, with $v$ zero outside a bounded set of the closed quadrant. Then

$$\begin{aligned}\int_Q(Lu)v\,dx\,dt={}&\int_Q u(Lv)\,dx\,dt\\&+\int_0^\infty(-u_t v+u v_t)(x,0)\,dx\\&+\int_0^\infty(u_x v-u v_x)(0,t)\,dt.\end{aligned}$$

The signs here use increasing $x$ for the boundary derivative, not the outward normal derivative at $x=0$. The test is not required to vanish on either face.

## Depends on

- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md): the linked encoding puts time first; here the ordered coordinates of the plane are written $(x,t)$, with space first.
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): at a fixed value of the other coordinate, integrate a derivative such as $\partial_t(u_t v-u v_t)$; compact support of the test removes the upper endpoint.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): apply the one-variable identities first in time and then in space.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=358), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.4.3, Example 11.4.4, (11.4.9)–(11.4.11) and the first integral identity on p. 348.
