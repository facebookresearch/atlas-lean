# Highest derivative test for interval Sobolev membership

Let $m\ge1$ and $I=(a,b)$ be a nonempty real interval, bounded or unbounded. Suppose $f\in L^2(I)$ and that the derivatives $f^{(j)}$, $0\le j<m$, are represented by locally absolutely continuous functions, with successive derivatives taken almost everywhere. Then $f\in H^m(I)$ if and only if $f^{(m)}\in L^2(I)$. In the reverse implication no separate global square-integrability hypothesis on the intermediate derivatives is necessary.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): near a finite endpoint the highest derivative is integrable on a finite tail. Repeatedly integrating there shows each lower representative has a finite limit and is bounded on that tail.
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): on the line, $|\xi|^{2j}\le1+|\xi|^{2m}$ for $0\le j\le m$. Once Fourier differentiation has identified the highest derivative, Plancherel gives square integrability of the intermediate derivatives. For an isolated infinite tail a smooth cutoff adds only lower-order terms on a compact interior set, where those representatives are bounded.

## Expansion

Attach the distributional differentiation rule for the Fourier transform on the real line and the identification of the transformed weak derivatives in §7.2, (7.21)–(7.24), p. 195. For a half-line use a smooth cutoff equal to one on its infinite tail before passing to the whole line.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=108), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.7, (2.120)–(2.121), p. 95, and the stated highest-derivative characterization (2.123), p. 96. The text points to a Fourier proof for an infinite endpoint; it does not give the localization argument in detail.
