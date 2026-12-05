# Schwartz convolution is its tempered Fourier multiplier

For a Schwartz kernel k and f∈Lp(R^n,C),1≤p≤infinity, the regular distribution of k*f equals F_inverse((F k)F i_p(f)).

## Proof sketch

For every Schwartz test phi, Fubini and Hölder/Young give integral(k*f)phi=integral f(k_reflected*phi). In R^n the identity F(k*phi)=F(k)F(phi) follows directly by the absolutely convergent double integral and the substitution x=y+z, using exp(−2pi i(y+z)·xi)=exp(−2pi i y·xi)exp(−2pi i z·xi). Apply this identity to the reflected test convolution to obtain multiplication by F k. This is exactly the transpose definition of the distributional multiplier. All integrals are absolutely controlled by the Lp norm of f and the dual Lp norm of the Schwartz test convolution, including both endpoints.

## Depends on

- [Lp functions embed as regular tempered distributions](../../../distributions/tempered-distributions/lp-regular-tempered-distribution.md)
- [Fourier transform on the native tempered-distribution space](../../../distributions/tempered-distributions/fourier-transform-tempered-distribution.md)

## Proof depends on

- [An L1 kernel acts boundedly on every Banach Lp](young-l-one-l-p-convolution.md)
- [Fourier transform on the Schwartz space](../fourier-transform-clm.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Proposition4.16 and its full Fubini proof, printed p.105.
- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §6.1 Fourier multipliers of Schwartz functionals.
