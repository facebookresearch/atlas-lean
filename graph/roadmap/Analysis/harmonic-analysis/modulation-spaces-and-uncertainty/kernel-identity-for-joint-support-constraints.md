# Kernel identity for a function with both support constraints

Let $A$ and $B$ be compact subsets of $\mathbb R^n$, $n\ge1$. Write $\mathbf 1_E$ for the indicator of a set $E$ and use the symmetric angular-frequency Fourier transform. The kernel

$$
K(x,y)=(2\pi)^{-n/2}\widehat{\mathbf 1_B}(y-x)\,\mathbf 1_A(y)
$$

is square integrable on $\mathbb R^n\times\mathbb R^n$. If $f\in L^2(\mathbb R^n)$ vanishes almost everywhere off $A$ and $\widehat f$ vanishes almost everywhere off $B$, then

$$
f(x)=\int_{\mathbb R^n}K(x,y)f(y)\,dy\qquad\text{for almost every }x.
$$

## Depends on

- [Subspace with prescribed compact spatial and Fourier supports](simultaneous-spatial-and-frequency-support-constraints.md)
- [Angular-frequency Fourier transform in square mean](angular-frequency-fourier-transform-in-square-mean.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Measurable scalar indicator function](../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md)
- [$L^2$ Fourier transforms as limits of integrals over balls](../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md)
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)): used after matching the frequency normalization.
- [Kernel formula for a Fourier multiplier with square-integrable symbol](fourier-multiplier-kernel-square-integrable-symbol.md)

## Expansion


The multiplier kernel formula supplies the representation with symbol $\mathbf 1_B$ and input $\mathbf 1_A f$. To finish the square-integrability argument, apply Plancherel to $\mathbf 1_B$ after the change of variables $p=y-x$ in the squared-kernel integral. For the cycle-frequency transform $\mathcal F_{\mathrm{cyc}}$ with phase $e^{-2\pi i\xi\cdot y}$ and no prefactor, Teschl's angular-frequency convention gives $\widehat g(p)=(2\pi)^{-n/2}(\mathcal F_{\mathrm{cyc}}g)(p/(2\pi))$; the squared prefactor cancels the Jacobian $dp=(2\pi)^n\,d\xi$ (§7.1, (7.3) and (7.10), pp. 187 and 190).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.1, p. 193, the two kernel displays and the integrability assertion in the proof of Theorem 7.12; (7.3) and (7.9), pp. 187 and 189.
