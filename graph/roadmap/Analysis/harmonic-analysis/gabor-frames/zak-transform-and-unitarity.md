# Zak transform and unitarity

The Zak transform maps $L^2(\mathbb{R})$ unitarily onto $L^2([0, 1]^2)$ as a quasi-periodic function on the phase plane and simultaneously diagonalizes the integer-lattice Gabor system $\mathcal{G}(g, 1, 1)$ by turning time-frequency shifts into Fourier exponentials on the unit square.

For a Schwartz function $f \in \mathcal{S}(\mathbb{R})$ (or $f \in S_0(\mathbb{R})$) and $(x, \omega) \in \mathbb{R}^2$, define the **Zak transform** $Z f$ by the absolutely convergent series

$$
(Z f)(x, \omega) = \sum_{k \in \mathbb{Z}} f(x - k)\,e^{2\pi i k \omega}.
$$

Then $Z$ extends uniquely to a unitary isomorphism $Z \colon L^2(\mathbb{R}) \to L^2([0, 1]^2)$ satisfying the **quasi-periodicity relations** for almost every $(x, \omega) \in \mathbb{R}^2$:

$$
(Z f)(x + 1, \omega) = e^{2\pi i \omega}\,(Z f)(x, \omega), \qquad (Z f)(x, \omega + 1) = (Z f)(x, \omega).
$$

For all $k, n \in \mathbb{Z}$, the Zak transform diagonalizes the critical-density Gabor shifts via

$$
Z\bigl(M_n T_k f\bigr)(x, \omega) = e^{2\pi i n x}\,e^{-2\pi i k \omega}\,(Z f)(x, \omega).
$$

Consequently, $\mathcal{G}(g, 1, 1)$ is a frame (equivalently a Riesz basis) for $L^2(\mathbb{R})$ with bounds $0 < A \le B$ if and only if $A \le |Z g(x, \omega)|^2 \le B$ for almost every $(x, \omega) \in [0, 1]^2$, and is an orthonormal basis if and only if $|Z g(x, \omega)| = 1$ almost everywhere.

## Depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)

## Sources

- A. J. E. M. Janssen, *Bargmann transform, Zak transform, and coherent states*, J. Math. Phys. 23 (1982), 720–731, §2, [doi:10.1063/1.525426](https://doi.org/10.1063/1.525426).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 8, §8.2–§8.3, Theorem 8.2.3 and Theorem 8.3.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
