# Energy of a one-dimensional Hermite factor

Let $h_{m,\omega}$ be the one-variable factor of the Cartesian Hermite products at frequency $\omega>0$. Its oscillator equation on the real line is

$$
-h_{m,\omega}''(s)+\omega^2 s^2 h_{m,\omega}(s)=(2m+1)\omega\,h_{m,\omega}(s),\qquad m=0,1,2,\ldots .
$$

## Depends on

- [Scaled Cartesian Hermite products in three dimensions](scaled-cartesian-hermite-products.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Expansion

- Prove that, for $A_\pm=\frac1{\sqrt2}\bigl(\sqrt\omega\,s\mp\frac1{\sqrt\omega}\frac{d}{ds}\bigr)$ and every twice differentiable function $f$ on $\mathbb R$, $-f''(s)+\omega^2s^2f(s)=\omega\bigl(2A_+A_-f+f\bigr)(s)$ (stated without proof in Teschl, 2014, §8.3, (8.37)–(8.39), p. 213).
- Prove that $[A_+A_-,A_\pm]=\pm A_\pm$ on smooth functions on $\mathbb R$ (stated without proof in Teschl, 2014, §8.3, (8.38) and (8.40), p. 213).
- Prove that if a smooth function $\psi$ satisfies $A_+A_-\psi=n\psi$, then $A_+A_-(A_+\psi)=(n+1)A_+\psi$ (Teschl, 2014, §8.3, p. 213).
- Prove that $\psi_0(s)=(\omega/\pi)^{1/4}e^{-\omega s^2/2}$ satisfies $A_-\psi_0=0$ (stated without proof in Teschl, 2014, §8.3, (8.41), p. 213).
- Prove that $\frac1{\sqrt{m!}}A_+^m\psi_0=h_{m,\omega}$ for every integer $m\ge0$ (stated without proof in Teschl, 2014, §8.3, (8.42)–(8.43), p. 213).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=225), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.3, pp. 212–213, (8.35), Hamiltonian factorization (8.39), and the number eigenfunctions (8.41)–(8.43).

## Related topics

- [Oscillator eigen-equation for v = 1](../../../../Physics/quantum-mechanics/particle-in-a-box-and-one-dimensional-models/osc-eigen-1.md)
