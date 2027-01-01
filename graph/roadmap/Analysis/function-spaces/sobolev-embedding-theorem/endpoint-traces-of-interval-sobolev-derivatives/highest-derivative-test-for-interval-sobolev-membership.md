# Highest derivative test for interval Sobolev membership

Let $m\ge1$ and $I=(a,b)$ be a nonempty real interval, bounded or unbounded. Suppose $f\in L^2(I)$ and that the derivatives $f^{(j)}$, $0\le j<m$, are represented by locally absolutely continuous functions, with successive derivatives taken almost everywhere. Then $f\in H^m(I)$ if and only if $f^{(m)}\in L^2(I)$. In the reverse implication no separate global square-integrability hypothesis on the intermediate derivatives is necessary.

Here $H^m(I)$ means $W^{m,2}(I)$ for the real and imaginary parts separately.

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=108), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.7, (2.120)–(2.121), p. 95, and the stated highest-derivative characterization (2.123), p. 96. The text points to a Fourier proof for an infinite endpoint; it does not give the localization argument in detail.
- Teschl, [§7.2, (7.21)–(7.24), p. 195](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=207), uses the $i\xi$ convention. For the $2\pi i\xi$ convention, see pinned Mathlib’s [Fourier transform of a distributional derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TemperedDistribution.lean#L542-L548) and [agreement of the tempered and $L^2$ transforms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L118-L123). The test-space identifications use [density of compactly supported Schwartz tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/CompactSupport.lean#L104-L106) and [uniqueness almost everywhere of locally integrable functions with equal test pairings](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean#L193-L199).
