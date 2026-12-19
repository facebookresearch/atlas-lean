# Normalized kernel for scalar forcing

Let $P$ be the characteristic polynomial of a monic constant-coefficient scalar equation of order $n\ge1$ and let $g:\mathbb R\to\mathbb C$ be continuous. Take $u$ to be the homogeneous solution normalized by

$$u^{(j)}(0)=0\ (0\le j<n-1),\qquad u^{(n-1)}(0)=1.$$

The solutions of $P(D)x=g$ on the real line are exactly the functions

$$x(t)=x_h(t)+\int_0^t u(t-s)g(s)\,ds,$$

as $x_h$ ranges over the homogeneous solutions. For $n=1$ the zero-derivative list is empty and the normalization is $u(0)=1$.

## Depends on

- [Characteristic polynomial at the driving exponent](characteristic-polynomial-at-the-driving-exponent.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../duhamel-variation-of-constants.md): the forcing enters the last coordinate of the companion system; take the first coordinate of (3.48).
- [Global existence and uniqueness for homogeneous linear ODEs](../../exists-unique-has-deriv-at-eq-continuous.md)
- [Normalized kernel as a companion evolution entry](normalized-kernel-as-a-companion-evolution-entry.md)

## Expansion


The companion evolution lemma identifies the normalized kernel as the first coordinate of the homogeneous solution starting from the last basis vector. To finish the reduction in Teschl's Problem 3.21, p. 80, show that the scalar forcing becomes a vector supported in the last coordinate, then take the first coordinate of the oriented integral in (3.48), p. 72. Check both directions of the correspondence between the forced system and the scalar equation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=86), AMS Graduate Studies in Mathematics 140, §3.3, (3.56)–(3.57), pp. 75–76, states the representation and the kernel's initial derivatives. Its proof is posed as an exercise in Problem 3.21, p. 80; for the reduction suggested there see the companion matrix (3.51), p. 74, and the system formula (3.48), p. 72.
