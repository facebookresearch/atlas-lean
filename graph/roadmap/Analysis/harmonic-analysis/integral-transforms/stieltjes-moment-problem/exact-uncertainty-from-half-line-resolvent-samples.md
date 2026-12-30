# Exact uncertainty from half-line resolvent samples

For a Borel probability $\mu$ on $[0,\infty)$ write $F_\mu(s)=\int_0^\infty (x+s)^{-1}\,d\mu(x)$ for $s>0$. No moment or upper support bound is imposed. Let $S\subset(0,\infty)$ be finite or countable, with distinct sampling parameters, and let $b>0$ be a probe. Among all pairs of probabilities giving the same exact samples, the worst possible discrepancy at the probe is

$$\sup_{F_\mu|_S=F_\nu|_S}|F_\mu(b)-F_\nu(b)|=\frac1b\prod_{s\in S}\left|\frac{\sqrt b-\sqrt s}{\sqrt b+\sqrt s}\right|.$$

The empty product is one; in general the product is the infimum of its finite subproducts. This is a **supremum over all common records**, not the diameter for each prescribed record. In particular, measuring $b$ gives zero uncertainty there.

The samples identify every probability on the half-line if and only if $\sum_{s\in S}\sqrt s/(1+s)=\infty$. If the sum is finite, then for each $b\notin S$ there are two indistinguishable probabilities with different values at $b$, both with strictly positive densities smooth on $(0,\infty)$. Both densities can be chosen between $\tfrac12 b/(b+x)^2$ and $\tfrac32 b/(b+x)^2$; they need not realize the full supremum. For example $s_j=j^\alpha$ and $s_j=j^{-\alpha}$ ($j\ge1$, $\alpha>0$) both give identification precisely for $\alpha\le2$.

## Depends on

- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Partial fraction decomposition over $\mathbb{R}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-real.md)
- [Lagrange interpolant](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md)
- [Helly's selection theorem](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Blaschke products](../../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-product.md)
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)

## Related topics

- [Stieltjes moment determinacy](stieltjes-moment-determinate.md): concerns power moments. Here the measurements are bounded rational functions and no power moments are assumed finite.

## Expansion

- The rational extremal function for finitely many sample points.
- Partial fractions and the alternating measures that attain the finite-sample bound.
- The passage from finite sets of samples to countably many.
- The relation between convergence of the product and the sum over the sample set.
- The Stieltjes representation producing two laws with the same samples.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), §3.2, (3.62) and Theorem 3.9, printed p. 112, for the Borel transform of a measure. The main result is derived here.
