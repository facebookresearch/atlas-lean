# The Hilbert Bessel scale equals the Besov2,2 scale

For every real s, H_2^s(R^n)=B_(2,2)^s(R^n), with equivalent norms.

## Proof sketch

Finite frequency overlap and sum_j psi_j=1 give c_s w_s²≤|psi_0|²+sum_(j≥1)2^(2s j)|psi_j|²≤C_s w_s² pointwise. If u∈H_2^s, apply Plancherel to its dyadic blocks and Tonelli to obtain the norm comparison. Conversely a Besov element belongs to H_2^s0 for some s0<s by its absolutely convergent block reconstruction. In those Fourier coordinates the same lower multiplier bound shows w_(s−s0)F_2(J^s0 u)∈L2. Distributional Fourier inversion identifies this with J^s u, so u belongs to H_2^s. The low-block-plus-sequence norm is equivalent to its quadratic version, so only norm equivalence is asserted.

## Depends on

- [Bessel-potential spaces H_p^s](../bessel-potential-scale/bessel-potential-space.md)
- [Inhomogeneous Besov spaces B_pq^s](besov-space.md)

## Proof depends on

- [Real interpolation of Bessel-potential spaces gives Besov spaces](bessel-to-besov-real-interpolation.md)
- [Dyadic blocks reconstruct a tempered distribution](../dyadic-decomposition/dyadic-distribution-reconstruction.md)
- [Plancherel norm and inner-product identities](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/l2-plancherel-identity.md)
- [Bessel symbols and potentials on tempered distributions](../bessel-potential-scale/bessel-symbol-and-potential.md)
- [L2 Fourier transforms agree with distributional Fourier transforms](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/l2-fourier-tempered-compatibility.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Theorem6.4.4, p=2 specialization, printed p.152.
