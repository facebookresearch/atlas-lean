# Scalar measures after applying a spectral integral

For a normalized PVM P and a finite real measurable g, if x∈D(g(P)), then the scalar
measure of g(P)x is |g|^2 mu_x: for every measurable E, mu_(g(P)x)(E)=integral_E |g|^2 d
mu_x.

## Proof sketch

For bounded g the spectral star representation and its norm identity give the formula on
every E. For the unbounded integral, apply the formula to g_n=g*1_(|g|≤n); its vectors
converge in Hilbert norm, so each bounded spectral projection has convergent squared
norm. Monotone convergence identifies the limit measure.

## Depends on

- [Self-adjointness of real measurable spectral integrals](unbounded-real-borel-calculus.md)

## Proof depends on

- [The bounded measurable spectral star representation](bounded-borel-functional-calculus.md)
- [The spectral-integral norm identity](spectral-integral-norm-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), equations(3.22)–(3.23) and bounded-cut extension(3.26)–(3.28), printed pp.91–92.
