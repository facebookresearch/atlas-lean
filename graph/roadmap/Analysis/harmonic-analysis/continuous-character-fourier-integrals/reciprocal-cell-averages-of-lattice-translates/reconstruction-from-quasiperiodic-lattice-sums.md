# Reconstruction from quasiperiodic lattice sums

Let $E$ be an invertible real $n\times n$ matrix, $n\ge1$, and let $\Gamma=E\mathbb Z^n$. Use angular frequencies: $\Gamma^*=\{k\in\mathbb R^n:k\cdot\ell\in2\pi\mathbb Z\text{ for all }\ell\in\Gamma\}$. Write $Q=E(0,1)^n$ and $Q^*=(2\pi E^{-T})(0,1)^n$ for the cells associated with these reciprocal bases. Bars on cells denote Lebesgue volume. Let $u:\mathbb R^n\to\mathbb C$ decay sufficiently rapidly for its lattice translates to be absolutely summable at each $x$. For $k\in\mathbb R^n$, define

$$B(k,x)=\frac{|Q|}{(2\pi)^n}\sum_{\ell\in\Gamma}e^{-ik\cdot\ell}u(x+\ell).$$

For $y\in\Gamma$ this sum obeys $B(k,x+y)=e^{ik\cdot y}B(k,x)$. The initial function is recovered pointwise by $u(x)=\int_{Q^*}B(k,x)\,dk$. The phase for translating $x$ has the opposite sign to the phase inside the sum.

## Depends on

- [Lattice spanned by a basis matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/basis-lattice.md): the columns of $E$ generate the direct lattice $E\mathbb Z^n$.
- [Dual lattice](../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the linked dual pairs integrally without $2\pi$. Multiplying that dual by $2\pi$ gives the angular-frequency lattice used here.
- [Exponential characters are continuous](../../fourier-series/exp-char-continuous.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Integral of a lattice character over a reciprocal cell](integral-of-a-lattice-character-over-a-reciprocal-cell.md): translate the index from $\ell$ to $\ell+y$ to get the quasiperiodic phase. When integrating in $k$, all nonzero translates have zero mean; the remaining term has coefficient $|Q||Q^*|/(2\pi)^n=1$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): at fixed $x$, the sum of $|u(x+\ell)|$ dominates the absolute values of all finite partial sums before normalization. It is constant in $k$ and integrable on the finite-volume cell; integration and summation may therefore be interchanged.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=182), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Theorem 4.B.1, (4.B.10)–(4.B.12), p. 172, and proof on p. 173. The translation reindexing is also displayed explicitly for the line after (5.1.A.3), pp. 180–181.

## Related topics

- [Zak transform and unitarity](../../gabor-frames/zak-transform-and-unitarity.md): on the common Schwartz class for $n=1$ and $E=1$, $B(2\pi\omega,x)=(2\pi)^{-1}(Zu)(x,\omega)$. The present formula averages over the reciprocal cell; it does not claim an $L^2$ unitary extension.
