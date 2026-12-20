# Differential equation for a planar integrating factor

Let $M,N,u$ be continuously differentiable real functions on an open region $D\subseteq\mathbb R^2$. If $u$ is an integrating factor for $M\,dx+N\,dy=0$ on $D$, then throughout $D$ it satisfies

$$
N u_x-M u_y=(M_y-N_x)u.
$$

Subscripts $x$ and $y$ denote partial derivatives.

## Depends on

- [Integrating factor for a planar differential equation](planar-integrating-factor.md)
- [Continuous differentiability on a set](../../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): the potential for the multiplied equation has equal mixed partial derivatives.
- [Product rule for partial derivatives](../../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): differentiate $uM$ in $y$ and $uN$ in $x$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §1.8.1, p. 65 (mixed partials of the potential), and §1.8.2, p. 68 (the two differentiated products and the resulting equation for the integrating factor).
