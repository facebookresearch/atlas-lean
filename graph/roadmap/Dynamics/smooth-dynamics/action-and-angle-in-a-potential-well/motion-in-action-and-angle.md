# Uniform angle motion on each periodic energy curve

Consider the unit-mass Hamiltonian $H(p,q)=p^2/2+U(q)$ in a well around a local minimum, with periodic orbits indexed uniquely by energy. In the action and angle variables $(I,\theta)$, the Hamiltonian is the energy $K(I)$, independent of $\theta$. If $T(E)$ denotes the period at energy $E$, the motion obeys

$$
\dot I=0,\qquad \dot\theta=K'(I)=\frac{2\pi}{T(K(I))}.
$$

## Depends on

- [Action of a periodic oscillation](action-of-a-periodic-oscillation.md)
- [The period as the energy derivative of the action](period-as-the-energy-derivative-of-action.md)
- [Angle measured from the left turning point](phase-from-the-left-turning-point.md)
- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Generating function on the positive-momentum branch](positive-momentum-generating-function.md)
- [The period as the energy derivative of the action](period-as-the-energy-derivative-of-action.md)
- [Hamiltonian Vector Field](../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

- Prove that for a function $S_2(P, q)$ with $\det \partial^2 S_2/\partial P\,\partial q \ne 0$, the relations $p = \partial S_2/\partial q$ and $Q = \partial S_2/\partial P$ define a canonical transformation $(p, q) \mapsto (P, Q)$ (Teschl, 2012, Section 8.4, (8.64)–(8.68)).
- Prove that the generating function $S$ of [Generating function on the positive-momentum branch](positive-momentum-generating-function.md) satisfies $\partial^2 S/\partial I\,\partial q \ne 0$ on the positive-momentum branch (used without proof in Teschl, 2012, Section 8.4, (8.72)–(8.73)).
- Prove that $K'(I) = 1/I'(E)$ for $E = K(I)$ (stated without proof in Teschl, 2012, Section 8.4, the sentence after (8.73)).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=256), AMS Graduate Studies in Mathematics 140, author's preliminary version, §8.4, pp. 244–245, (8.71)–(8.74), especially (8.74) and the formula for the frequency directly below it; §8.3, p. 239, (8.43).
