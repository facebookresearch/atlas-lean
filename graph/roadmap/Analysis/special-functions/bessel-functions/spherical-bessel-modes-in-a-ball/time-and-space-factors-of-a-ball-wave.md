# Time and space factors of a ball wave

For a product mode $u(t,x)=T(t)v(x)$ in the ball there is a separation constant $\lambda$ for which

$$-\Delta v=\lambda v,\qquad T''=-c^2\lambda T.$$

The spatial factor satisfies the same homogeneous wall condition as the wave: $v=0$ on the sphere for a Dirichlet wall, or $\partial_r v=0$ there for a Neumann wall.

## Depends on

- [Separated wave and wall data in a ball](separated-wave-and-wall-data-in-a-ball.md)

## Proof depends on

- [Second-order Leibniz rule](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-pderiv-mul.md): the differentiations in time and in each spatial coordinate give $T''v=c^2T\Delta v$, since the other factor is independent of the differentiated variable.

## Expansion

Attach the separation in (8.1.17)–(8.1.19), p. 273, using one time with $T\ne0$ and one interior point with $v\ne0$ to obtain the two equations everywhere and transfer the homogeneous wall condition without dividing at nodes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=283), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.1.4, p. 273, (8.1.17)–(8.1.19).
