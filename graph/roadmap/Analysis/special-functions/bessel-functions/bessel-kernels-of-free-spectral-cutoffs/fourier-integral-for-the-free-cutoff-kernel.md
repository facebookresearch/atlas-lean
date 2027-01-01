# Fourier integral for the free cutoff kernel on the line

Let $E>0$, $k=\sqrt E$ and $P_E=\mathbf 1_{[0,E)}(H_0)$, where $H_0=-d^2/dx^2$ has domain $H^2(\mathbb R)$ in complex $L^2(\mathbb R,dx)$. Its convolution kernel has the continuous representative

$$
K_E(s)=\frac{1}{2\pi}\int_{-k}^{k}e^{i\xi s}\,d\xi
\qquad(s\in\mathbb R).
$$

In particular, $K_E\in L^2(\mathbb R,dx)$ and for every $f\in L^2(\mathbb R,dx)$ the function

$$
x\longmapsto\int_{\mathbb R}K_E(x-y)f(y)\,dy
$$

is a continuous representative of $P_E f$, with absolute convergence for every $x\in\mathbb R$.

## Depends on

- [Fourier representation of the free energy projection on the line](free-energy-projection-in-fourier-coordinates.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Complex exponential in real coordinates](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Convolution kernel of a square-integrable Fourier symbol](../../../operator-theory/integral-and-multiplication/free-laplacian/kernel-of-a-square-integrable-fourier-multiplier.md): the symbol is the indicator of $(-k,k)$.
- [Agreement of the Fourier transform with the integral on $L^1\cap L^2$](../../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the forward integral there has no normalising factor.
- [Plancherel inner-product identity](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Identify the inverse unitary transform of the interval indicator with its positive-phase integral, keeping the angular-frequency normalisation. Check the continuity of this representative and the integrability of each translated pairing with $f$.

## Sources

The integral representation is derived here. For the operator and cutoff conventions:

- [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS, Graduate Studies in Mathematics 157, 2014, §7.3, (7.31)–(7.32), p. 198; §7.5, (7.63), p. 204)][teschl2014mathematical] (not read; unverified).

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=216
