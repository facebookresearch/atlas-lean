# Polynomial coefficients as Fourier coefficients

Let $p$ be a complex polynomial. For every natural number $n$, the Fourier coefficient at frequency $n$ of the $2\pi$-periodic function $\theta\mapsto p(e^{i\theta})$ equals the coefficient of $X^n$ in $p$. The coefficient uses the normalized angular integral, with the factor $e^{-in\theta}$ in the integrand and normalization $1/(2\pi)$. No assertion about negative frequencies belongs to this natural-frequency lemma.

## Idea

The monomial of degree three traces the third circular harmonic. Averaging against its conjugate singles out that monomial and cancels every other degree.

## Statements

- [Reading a polynomial on the unit circle](reading-a-polynomial-on-the-unit-circle.md) (`Polynomial.fourierCoeff_toAddCircle_natCast`)
