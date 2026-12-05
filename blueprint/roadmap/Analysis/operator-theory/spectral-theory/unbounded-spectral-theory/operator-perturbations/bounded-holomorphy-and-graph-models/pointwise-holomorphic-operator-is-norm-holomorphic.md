# Pointwise holomorphy of bounded operators implies operator-norm holomorphy

For complex Banach X,Y, open U⊂C and bounded linear B(z):X→Y for z∈U, if B(z)x is holomorphic for every x∈X, then z↦B(z) is bounded-holomorphic.

## Proof sketch

For a compact circle, pointwise continuity bounds ||B(z)x|| for every x; UBP on complete X gives a common operator bound M. Define coefficient maps B_n x by the Y-valued Cauchy integrals of B(ζ)x/(ζ-z0)^(n+1). They are bounded linear with ||B_n||≤M r^-n. The scalar geometric kernel expansion, applied through Banach Cauchy, gives B(z)x=sum_n B_n x(z-z0)^n. This series converges absolutely in the complete operator space, so it is the operator-norm Taylor series of B. On each smaller disk the differentiated polynomial series also converges uniformly by the n-weighted geometric estimate; the theorem on uniform limits of derivatives proves the operator-norm derivative.

## Depends on

- [Holomorphic bounded-operator families](bounded-holomorphic-operator-family.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)
- [Banach-valued Cauchy integral formula](../../../../strongly-continuous-semigroups/analytic-semigroups/contour-construction/banach-cauchy-integral-formula.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)
- [Banach circle-path and circle-integral comparison](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/banach-circle-path-integral-comparison.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), III Theorem 3.12 and VII §1.1, pp. 152–153 and 365; explicit coefficient proof.
