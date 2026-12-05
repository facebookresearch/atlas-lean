# Low mod-two coefficients ignore a sufficiently large binary power

For u∈Z and nonnegative integers r,N define binom(u,r) as the coefficient of z^r in (1+z)^u∈Z[[z]]. If r<2^N and u+2^N≥0, then $\binom{u+2^N}{r}\equiv\binom ur\pmod2$. The same statement applies coefficientwise to the finite sums in the spectrum power formula.

## Proof sketch

Nonnegative upper entries agree with ordinary binomial coefficients by the
binomial theorem. The unit $1+z$ has an integral formal inverse, so the
coefficient definition also covers every negative upper entry. Over
$\mathbb F_2[[z]]$, iterated squaring gives $(1+z)^{2^N}=1+z^{2^N}$.
Multiplying $(1+z)^u$ by this last factor changes no coefficient of degree
below $2^N$. No assertion of analytic convergence is used.

## Depends on

- [Formal power series](../../../../Algebra/polynomials/formal-power-series.md)
- [Ordinary binomial coefficient](../../../../Combinatorics/binomial-coefficients/generalized-binomial-coefficients/ordinary-binomial-coefficients/binomial-coefficient.md)

## Sources

- R. Bruner, J. P. May, J. McClure and M. Steinberger, H-infinity Ring Spectra and Their Applications, Lecture Notes in Mathematics 1176, Springer (1986) — [source edition](https://www.math.uchicago.edu/~may/BOOKS/h_infty.pdf), III §1.1(8) and the large-power/classical-binomial discussion, printed p. 58.
- L. G. Lewis Jr., J. P. May and M. Steinberger, with contributions by J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer (1986) — [source edition](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), VIII Theorem 3.1 and coefficient comparison after it, printed pp. 401–402.
