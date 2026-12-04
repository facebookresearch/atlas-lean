# Resolvent truncations of the self-adjoint bounded transform

Let D be densely defined self-adjoint on a complex Hilbert space, and set $f(x)=x/\sqrt{1+x^2}$. For L≥0 define

$$h_L(x)=\frac2\pi\frac{x}{\sqrt{1+x^2}}\arctan\frac{L}{\sqrt{1+x^2}}.$$

Then h_L is continuous and vanishes at infinity, $\|h_L(D)\|\le1$, and $h_L(D)\to f(D)$ strongly as L→∞. With $R_D(z)=(D-zI)^{-1}$ one has the norm-Riemann integral

$$h_L(D)=\frac1\pi\int_0^L\bigl(R_D(i\sqrt{1+t^2})+R_D(-i\sqrt{1+t^2})\bigr)dt.$$

## Proof sketch

The scalar resolvent sum is twice x/(x²+1+t²); arctangent integration gives h_L. On a finite t interval its derivative is bounded uniformly in the spectral variable, so scalar Riemann sums converge uniformly and the bounded spectral calculus makes them converge in operator norm. The displayed bound follows from |h_L|≤1. On every bounded spectral window h_L→f uniformly; the spectral windows tend strongly to the identity and the functions have uniform bound1, proving strong convergence on every vector.

## Depends on

- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)
- [The bounded measurable spectral star representation](../bounded-borel-functional-calculus.md)

## Proof depends on

- [Arbitrary-Hilbert self-adjoint spectral resolution](../unbounded-self-adjoint-spectral-resolution.md)
- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem3.1 and bounded spectral integration(3.16)–(3.22), pp.90–91; nonreal resolvents, Theorem2.18 and(2.81). The arctangent truncation is the stated scalar-integration deduction.
