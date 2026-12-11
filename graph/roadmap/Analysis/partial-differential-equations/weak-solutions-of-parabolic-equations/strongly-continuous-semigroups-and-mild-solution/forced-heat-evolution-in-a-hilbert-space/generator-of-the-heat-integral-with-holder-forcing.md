# Action of the heat generator on the time integral with Hölder forcing

Let $A:D(A)\subset H\to H$ be self-adjoint on a complex Hilbert space, with $\langle Av,v\rangle\le0$ for $v\in D(A)$. For $s\ge0$ write $S(s)=e^{sA}$, defined by the spectral function $\lambda\mapsto e^{s\lambda}$ on the nonpositive spectrum of $A$. Let $\alpha>0$ and let $h:[0,\infty)\to H$ be locally $\alpha$-Hölder: on each compact time interval $\|h(s)-h(t)\|\le C|s-t|^\alpha$ for some finite $C$ depending on the interval. For $t>0$ let $w(t)=\int_0^t S(t-s)h(s)\,ds$. Then $w(t)\in D(A)$ and

$$
 Aw(t)=S(t)h(t)-h(t)+\int_0^t AS(t-s)\bigl(h(s)-h(t)\bigr)\,ds.
$$

In the last integral $AS(t-s)$ acts for $s<t$; no value of $Ah(t)$ is required.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the exponential is evaluated on the spectrum of $A$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Hölder continuity on a set](../../../singularity-formation-for-the-euler-equations/holder-on.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [A closed operator commutes with integration of graph-continuous paths](integration-of-a-path-in-the-domain-of-a-closed-operator.md)
- [Joint continuity of spectral heat evolution along a continuous path](joint-continuity-of-spectral-heat-evolution-along-a-path.md)
- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach closedness of a self-adjoint operator and the $k=1$ smoothing estimate (44.10) giving the integrable majorant proportional to $(t-s)^{\alpha-1}$ for the shifted difference in Driver’s proof, pp. 945–946.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=165), UC San Diego lecture notes, June 9, 2003, §44.1, proof of Theorem 44.22, zero initial data and shifted integrals, printed p. 945, and the domain conclusion and displayed formula for $Au(t)$, p. 946; Corollary 44.17, p. 940; Theorem 44.13, (44.10), p. 939.
