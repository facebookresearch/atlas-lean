# Classical forced heat evolution for locally Hölder forcing

Let $A:D(A)\subset H\to H$ be self-adjoint on a complex Hilbert space, with $\langle Av,v\rangle\le0$ for $v\in D(A)$. For $s\ge0$ write $S(s)=e^{sA}$, defined by the spectral function $\lambda\mapsto e^{s\lambda}$ on the nonpositive spectrum of $A$. Let $\alpha>0$ and let $h:[0,\infty)\to H$ be locally $\alpha$-Hölder: on each compact time interval $\|h(s)-h(t)\|\le C|s-t|^\alpha$ for some finite $C$ depending on the interval.

For any initial vector $u_0\in H$, set

$$
u(t)=S(t)u_0+\int_0^t S(t-s)h(s)\,ds,\qquad t\ge0.
$$

This is the unique $H$-valued function continuous on $[0,\infty)$ and continuously differentiable on $(0,\infty)$ with $u(t)\in D(A)$ at positive times that satisfies

$$
 u(0)=u_0,\qquad u'(t)=Au(t)+h(t)\quad(t>0).
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the exponential is evaluated on the spectrum of $A$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Hölder continuity on a set](../../../singularity-formation-for-the-euler-equations/holder-on.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Classical forced heat evolution for graph-continuous forcing](forced-heat-evolution-with-graph-continuous-forcing.md)
- [Joint continuity of spectral heat evolution along a continuous path](joint-continuity-of-spectral-heat-evolution-along-a-path.md)
- [Action of the heat generator on the time integral with Hölder forcing](generator-of-the-heat-integral-with-holder-forcing.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

Attach the continuity estimate for the generator applied to the zero-initial-data time integral and passage from the shifted integrated equation to the unshifted one in Driver’s proof of Theorem 44.22, pp. 946–947.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=165), UC San Diego lecture notes, June 9, 2003, §44.1, Theorem 44.22, printed p. 945 and proof pp. 945–947; Theorem 44.13, pp. 938–939, for $S$.

## Related topics

- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): the bounded-generator version for a continuous forcing term.
