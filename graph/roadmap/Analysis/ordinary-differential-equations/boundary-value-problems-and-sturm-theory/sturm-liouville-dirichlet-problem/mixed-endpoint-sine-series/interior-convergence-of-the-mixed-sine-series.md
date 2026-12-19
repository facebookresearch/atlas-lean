# Interior expansion in the mixed-endpoint sine modes

Let $f:[0,\pi/2]\to\mathbb R$ be continuous and piecewise smooth: on each open piece of a finite partition it is continuously differentiable, with finite limits of the derivative from within the piece at both ends. For each integer $n\ge1$ put

$$
y_n(x)=\sin((2n-1)x),\qquad c_n=\frac{4}{\pi}\int_0^{\pi/2} f(s)y_n(s)\,ds.
$$

Then at every interior point,

$$
f(x)=\lim_{N\to\infty}\sum_{n=1}^N c_n y_n(x)\qquad (0<x<\pi/2).
$$

The conditions $y_n(0)=0$ and $y_n'(\pi/2)=0$ apply to the modes. No value or slope condition is required of $f$ at either endpoint.

## Depends on

- [Mixed value and slope eigenproblem on the half-pi interval](mixed-endpoint-eigenproblem.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Is Piecewise Continuous](../../../../../Biology/systems-biology/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): use one real component for the derivative on the pieces.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Proof depends on

- [Odd-square eigenvalues for mixed endpoint conditions](odd-square-eigenvalues.md)
- [Squared integral norm of a mixed-endpoint sine mode](squared-integral-norm-of-a-mixed-sine-mode.md)
- [Weighted coefficient of an eigenfunction](weighted-eigenfunction-coefficient.md): here $r=1$.
- [Interior convergence of a regular Sturm–Liouville series](interior-convergence-of-a-regular-eigenfunction-series.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=279), sixth edition, version 6.12, §4.3.2, p. 211, for piecewise smoothness; §5.1.4, (5.3)–(5.4), pp. 278–279, Theorem 5.1.4, p. 279, and Example 5.1.4, pp. 279–280, for the modes, coefficient and interior convergence.
