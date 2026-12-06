# Uniform Lp bounds for dyadic Bessel multipliers

For the chosen dyadic cutoffs, each Delta_j acts boundedly on regular Lp with a norm bounded independently of j. For any real r and j≥1, a smooth auxiliary cutoff equal1 on supp psi_j makes w_r times that cutoff an Lp Fourier multiplier of norm at most C_r2^(r j), and w_(-r) times it has norm at most C_r2^(−r j). The corresponding low-frequency bounds are constants. All1≤p≤infinity are allowed.

## Proof sketch

The plain dyadic kernels are rescalings2^(j n)k(2^j·), so their L1 norm is constant. For the weighted auxiliary symbol, divide by2^(r j) and rescale xi=2^j eta. On a fixed annulus away from0 this becomes(2^(−2j)+4pi²||eta||²)^(r/2) times a fixed smooth cutoff; all needed derivatives are uniformly bounded for2^(−2j)∈[0,1]. The compact-symbol kernel estimate, scaling invariance of the L1 norm and Young’s inequality give the bound. Repeat with−r. The low-frequency symbols are fixed smooth compact functions.

## Depends on

- [Inhomogeneous dyadic Fourier blocks](dyadic-fourier-blocks.md)
- [Bessel symbols and potentials on tempered distributions](../bessel-potential-scale/bessel-symbol-and-potential.md)

## Proof depends on

- [Smooth compact Fourier symbols have L1 kernels](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/smooth-compact-symbol-kernel-bound.md)
- [An L1 kernel acts boundedly on every Banach Lp](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/young-l-one-l-p-convolution.md)
- [Schwartz convolution is its tempered Fourier multiplier](../../../harmonic-analysis/fourier-transform/l2-and-tempered-fourier-analysis/schwartz-convolution-tempered-multiplier.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [source edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Lemma6.2.1 and its multiplier proof via Lemma6.1.5, printed p.140.
