# Low mod-two coefficients ignore a sufficiently large binary power

For u∈Z and nonnegative integers r,N define binom(u,r) as the coefficient of z^r in (1+z)^u∈Z[[z]]. If r<2^N and u+2^N≥0, then $\binom{u+2^N}{r}\equiv\binom ur\pmod2$. The same statement applies coefficientwise to the finite sums in the spectrum power formula.

## Proof sketch

The unit1+z has an integral formal inverse, so all integer powers are defined. In F2[[z]], (1+z)^(2^N)=1+z^(2^N). Multiply (1+z)^u by this expression; coefficients below2^N are unchanged. This proves the negative-upper-entry convention directly.

## Depends on

## Sources

- R. Bruner, J. P. May, J. McClure and M. Steinberger, H-infinity Ring Spectra and Their Applications, Lecture Notes in Mathematics1176, Springer,1986 — [source edition](https://www.math.uchicago.edu/~may/BOOKS/h_infty.pdf), III1.1(8) and the large-power/classical-binomial discussion,printed58.
- L. G. Lewis Jr., J. P. May and M. Steinberger, with contributions by J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics1213, Springer,1986 — [source edition](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), VIII Theorem3.1 and coefficient comparison after it,printed401–402.
