# Continuous sine kernel of the free projection on the line

Let $H_0=-d^2/dx^2$ with domain $H^2(\mathbb R)$ in complex $L^2(\mathbb R,dx)$. For $E>0$, Teschl's formula at positive distance for the convolution kernel of $P_E=\mathbf 1_{[0,E)}(H_0)$ extends continuously to all $x,y\in\mathbb R$ as

$$
K_E(x-y)=
\begin{cases}
\displaystyle\frac{\sin(\sqrt E\,(x-y))}{\pi(x-y)}, & x\ne y,\\[6pt]
\displaystyle\frac{\sqrt E}{\pi}, & x=y.
\end{cases}
$$

Off the diagonal this agrees with the radial Bessel kernel in dimension one at $r=|x-y|$. For $E\le 0$ the projection and its continuous kernel are zero.

## Depends on

- [Fourier integral for the free cutoff kernel on the line](fourier-integral-for-the-free-cutoff-kernel.md)
- [Radial Bessel kernel of a free spectral cutoff](radial-bessel-kernel-of-a-free-spectral-cutoff.md)
- [Real square root](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Complex sine on the real axis](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md)

## Proof depends on

- [Fourier representation of the free energy projection on the line](free-energy-projection-in-fourier-coordinates.md): includes nonpositive energies.
- [Band integral of a complex exponential is a sinc kernel](../../../control-theory/transfer-functions-and-feedback/sampled-data-systems/band-limited-signals-and-sampling/integral-cexp-band-eq-sinc.md): the phase there uses ordinary frequency, not angular frequency.
- [Sine evaluation of the half-order Bessel series](sine-evaluation-of-the-half-order-bessel-series.md)

## Expansion

Match the band integral at period $T=\pi/\sqrt E$ with the angular-frequency kernel. Treat $x=y$ separately and compare the two off-diagonal formulas at positive distance.

## Sources

The continuous extension to the diagonal is derived here. The credit below is for the sine kernel at positive distance and the operator and projection conventions (not read; unverified).

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.5, first elementary case following (7.64), p. 204, with the projection convention in (7.63); §7.3, (7.31)–(7.32), p. 198.
