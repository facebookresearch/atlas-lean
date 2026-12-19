# The period as the energy derivative of the action

In a family of periodic orbits of $H(p,q)=p^2/2+U(q)$ surrounding a local minimum of $U$, suppose the orbit is uniquely specified by its energy $E\in J$, for an open interval $J$. Let $I(E)$ be its action, $T(E)$ the time for one circuit, and $q_-(E)<q_+(E)$ its turning positions. The energy derivative of the action satisfies

$$
\frac{dI}{dE}(E)=\frac{1}{\pi}\int_{q_-(E)}^{q_+(E)}\frac{ds}{\sqrt{2(E-U(s))}}=\frac{T(E)}{2\pi}>0.
$$

Thus the energy in this family can be written as a function $K:I(J)\to J$ of the action, with $E=K(I)$.

## Depends on

- [Action of a periodic oscillation](action-of-a-periodic-oscillation.md)
- [Action integral between the turning points](action-between-the-turning-points.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Action integral between the turning points](action-between-the-turning-points.md)

## Expansion

- Prove that $\frac{d}{dE}\int_{q_-(E)}^{q_+(E)}\sqrt{2(E - U(s))}\,ds = \int_{q_-(E)}^{q_+(E)}\frac{ds}{\sqrt{2(E - U(s))}}$ for $E \in J$ (stated without proof in Teschl, 2012, Section 8.4, (8.71)).
- Prove that a solution of $\ddot x = -U'(x)$ with energy $E$ and positive velocity takes time $\int_{x_0}^{x}\frac{d\xi}{\sqrt{2(E - U(\xi))}}$ to move from $x_0$ to $x$ (stated without proof in Teschl, 2012, Section 6.7, (6.47)).
- Prove that the period $T(E)$ is twice the travel time from $q_-(E)$ to $q_+(E)$ (stated without proof in Teschl, 2012, Section 8.4, (8.71)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=255), AMS Graduate Studies in Mathematics 140, author's preliminary version, §8.4, p. 244, (8.71) and the sentence following it, using the travel-time integral in §6.7, (6.47), pp. 203–204.
