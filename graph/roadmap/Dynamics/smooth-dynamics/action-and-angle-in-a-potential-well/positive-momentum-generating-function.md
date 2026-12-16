# Generating function on the positive-momentum branch

For the family of periodic oscillations around a local minimum of $U$ in $H(p,q)=p^2/2+U(q)$, write $E=K(I)$ for energy as a function of action. Let $q_-(E)$ and $q_+(E)$ be the left and right turning points. On the part of the orbit with $p>0$ and $q_-(E)<q<q_+(E)$, use

$$
S(I,q)=\int_{q_-(K(I))}^{q}\sqrt{2\bigl(K(I)-U(s)\bigr)}\,ds.
$$

Its position derivative is the momentum, $\partial_q S=p$. Its action derivative is the angle, with the representative measured from the left turning point:

$$
\partial_I S=\frac{1}{I'(E)}\int_{q_-(E)}^{q}\frac{ds}{\sqrt{2(E-U(s))}}=\frac{2\pi t}{T(E)},
$$

where $t$ is the travel time to $q$ on this branch and $T(E)$ is the period.

## Depends on

- [Action of a periodic oscillation](action-of-a-periodic-oscillation.md)
- [Action integral between the turning points](action-between-the-turning-points.md)
- [The period as the energy derivative of the action](period-as-the-energy-derivative-of-action.md)
- [Angle measured from the left turning point](phase-from-the-left-turning-point.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Coordinate Derivative](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)

## Proof depends on

- [Action integral between the turning points](action-between-the-turning-points.md)
- [The period as the energy derivative of the action](period-as-the-energy-derivative-of-action.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

- Prove that on the part of the orbit of energy $E$ with $p > 0$ the momentum is $p = \sqrt{2(E - U(q))}$ (stated without proof in Teschl, 2012, Section 8.4, (8.72)).
- Prove that $\partial_q S(I, q) = \sqrt{2(K(I) - U(q))}$ for $q_-(K(I)) < q < q_+(K(I))$ (stated without proof in Teschl, 2012, Section 8.4, (8.72)).
- Prove that $\partial_I S(I, q) = K'(I)\int_{q_-(K(I))}^{q}\frac{ds}{\sqrt{2(K(I) - U(s))}}$ (stated without proof in Teschl, 2012, Section 8.4, (8.73)).
- Prove that $K'(I) = 1/I'(E)$ for $E = K(I)$ (stated without proof in Teschl, 2012, Section 8.4, the sentence after (8.73)).
- Prove that a solution of $\ddot x = -U'(x)$ with energy $E$ and positive velocity takes time $\int_{x_0}^{x}\frac{d\xi}{\sqrt{2(E - U(\xi))}}$ to move from $x_0$ to $x$ (stated without proof in Teschl, 2012, Section 6.7, (6.47)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=255), AMS Graduate Studies in Mathematics 140, author's preliminary version, §8.4, pp. 243–244, (8.64)–(8.66) and (8.70)–(8.73); §6.7, pp. 203–204, (6.47).

## Related topics

- [Jacobi's complete integral theorem](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/jacobi-complete-integral-theorem.md)
