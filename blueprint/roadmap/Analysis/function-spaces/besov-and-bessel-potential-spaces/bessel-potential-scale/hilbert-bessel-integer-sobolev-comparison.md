# Integer Hilbert Bessel spaces are weak Sobolev spaces

For an integer m≥0, H_2^m(R^n) consists exactly of complex L2 functions whose real and imaginary parts belong to the existing real W^(m,2)(R^n). If D^alpha u=D^alpha(Re u)+iD^alpha(Im u), then||u||_(H_2^m)²=sum_(|alpha|≤m)[m!/((m−|alpha|)!alpha!)]||D^alpha u||2². Thus the usual unweighted Sobolev2-norm is equivalent to this Bessel norm.

## Proof sketch

The polynomial identity(1+sum_j t_j²)^m=sum_(|alpha|≤m)m!/((m−|alpha|)!alpha!) product_j t_j^(2alpha_j) gives the norm identity by Plancherel with t_j=2pi xi_j. If u lies in the Bessel space, each derivative multiplier is L2 and its inverse Fourier transform is the required weak derivative. Conversely the real/imaginary weak identities extend from compact tests to Schwartz tests by smooth cutoff and L2 bounds, so the tempered Fourier derivative formula identifies every derivative multiplier as L2. The same polynomial identity then makes the weighted Bessel norm finite. Complexification is componentwise; no different definition is substituted for the native real W^(m,2) page.

## Depends on

- [Bessel-potential spaces H_p^s](bessel-potential-space.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Plancherel norm and inner-product identities](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/l2-plancherel-identity.md)
- [Fourier symbols of tempered partial derivatives](../../../distributions/tempered-distributions/fourier-partial-derivative.md)
- [Lp functions embed as regular tempered distributions](../../../distributions/tempered-distributions/lp-regular-tempered-distribution.md)
- [L2 Fourier transforms agree with distributional Fourier transforms](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/l2-fourier-tempered-compatibility.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem6.2.3, integer-order comparison, p=2 specialization, printed pp.141–142.
- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [source edition](https://www.math.utoronto.ca/almut/Brezis.pdf), §9.1 weak derivative conventions.
