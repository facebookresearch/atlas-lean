# Interior expansion in the mixed-endpoint sine modes

Let $f:[0,\pi/2]\to\mathbb R$ be continuous and piecewise smooth: on a finite partition its restrictions to the open pieces are continuously differentiable, with finite limits of the derivative from within each piece at its endpoints. For $n\ge1$ write $y_n(x)=\sin((2n-1)x)$. These modes have squared integral norm

$$\int_0^{\pi/2} y_n(s)^2\,ds=\frac{\pi}{4}.$$

The expansion of $f$ in these modes is

$$c_n=\frac{4}{\pi}\int_0^{\pi/2} f(s)y_n(s)\,ds,\qquad f(x)=\lim_{N\to\infty}\sum_{n=1}^N c_n y_n(x)\quad(0<x<\pi/2).$$

The mixed conditions apply to the eigenfunctions. No value or slope condition on $f$ at either endpoint is assumed in this interior convergence statement.

## Depends on

- [Mixed value and slope eigenproblem on the half-pi interval](mixed-endpoint-eigenproblem.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): $f$ is continuous on the closed interval.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) and [Is Piecewise Continuous](../../../../../Biology/systems-biology/cells-and-tissues/cell-and-tissue-dynamics/cellular-and-biochemical-dynamics/optimal-enzyme-allocation-in-metabolic-pathways/is-piecewise-continuous.md): use differentiability on the pieces and finite one-sided derivative limits, with a single real component for the latter predicate.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the weight is one.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): order the modes by increasing eigenvalue.

## Proof depends on

- [Odd-square eigenvalues for mixed endpoint conditions](odd-square-eigenvalues.md): these are all the eigenfunctions required in Lebl’s expansion, one representative for each eigenvalue.
- [Singular system of Volterra integration on an interval](../../../../operator-theory/integral-and-multiplication/volterra-operator/on-l2/singular-system-on-an-interval.md): for $a=0$, $b=\pi/2$ and index $n-1$, its normalized output sine is $(2/\sqrt{\pi})y_n$. Its unit squared norm gives $\int_0^{\pi/2}y_n(s)^2\,ds=\pi/4$; orthonormality alone does not give the asserted pointwise convergence.

## Expansion

Attach the weighted coefficient formula (5.4) and the interior pointwise convergence result of Theorem 5.1.4, p. 279, specialized to unit weight and the mixed endpoint conditions of Example 5.1.4.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §5.1.4, equations (5.3)–(5.4), pp. 278–279, Theorem 5.1.4, p. 279, and Example 5.1.4, pp. 279–280, especially the norm and coefficient on p. 280; §4.3.2, p. 211, for piecewise smoothness.
