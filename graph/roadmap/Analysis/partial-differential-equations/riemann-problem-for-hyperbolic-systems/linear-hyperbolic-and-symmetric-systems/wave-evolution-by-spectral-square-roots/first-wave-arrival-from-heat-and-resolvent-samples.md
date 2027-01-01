# First wave arrival from heat and resolvent samples

Let $A\ge0$ be self-adjoint on a complex Hilbert space $H$, and let $P:X\to H$ and $Q:H\to Y$ be bounded operators between complex Hilbert spaces. Apply $P$ to the initial displacement of a wave with zero initial velocity, and observe its displacement through $Q$. Define the first arrival by

$$W(r)=Q\cos(r\sqrt A)P,\qquad d=\inf\{r\ge0:W(r)\ne0\},\qquad\inf\varnothing=\infty.$$

This is the end of the interval of silence; it need not be a time at which $W(d)$ itself is nonzero. For every arithmetic progression $s_n=s_0+nh$, with $s_0,h>0$, the **operator norms** of a sampled resolvent and of a sampled heat evolution give

$$\limsup_{n\to\infty}\frac{\log\|s_n Q(A+s_n^2 I)^{-1}P\|}{s_n}=-d,\qquad
\limsup_{n\to\infty}\frac{\log\|Q e^{-A/(4s_n)}P\|}{s_n}=-d^2.$$

Use $\log0=-\infty$. The conclusions include $d=0$ and $d=\infty$; no positivity of the observed transfer, finite propagation hypothesis on the underlying operator, or continuity of $W$ in operator norm is needed. For every $s>0$, the corresponding forward bounds are $\|Q\|\|P\|e^{-sd}/s$ and $\|Q\|\|P\|\operatorname{erfc}(\sqrt{s}\,d)$, respectively, where $\operatorname{erfc}(z)=2\pi^{-1/2}\int_z^\infty e^{-u^2}du$ (both bounds are zero at infinite delay).

The limsup and the sampling hypothesis matter. For any prescribed finite $d>0$ there are a nonnegative self-adjoint $A$ on a complex Hilbert space $H$ and orthogonal projections $P,Q$ of rank one on $H$ (so $X=Y=H$), with orthogonal ranges, for which the wave first arrives at $d$, yet **every** resolvent transfer at $s=2^j-1$, $j\ge1$, vanishes. A separate choice of $A$, $P$ and $Q$ of the same kind gives the same failure for the heat transfer at those parameters. Thus even the full integer sequence need not have an ordinary logarithmic limit.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Complementary error function](../../../parabolic-equations/heat-equation/fick-diffusion/erfc.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Gaussian integral](../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Orthogonal projection onto the line of a unit vector](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Related topics

- [Sine propagator for an abstract wave equation](abstract-wave-sine-propagator.md): the companion propagator, which acts on the initial velocity.

## Expansion

A good expansion links:

- The integrals $\int_0^\infty e^{-sr}\cos(kr)\,dr=s/(s^2+k^2)$ and $2\sqrt{s/\pi}\int_0^\infty e^{-sr^2}\cos(kr)\,dr=e^{-k^2/(4s)}$.
- Subordination: the matrix entries of $sQ(A+s^2I)^{-1}P$ and $Qe^{-A/(4s)}P$ are Laplace and Gaussian transforms of the matrix entries of $W$.
- The forward bounds $\|Q\|\|P\|e^{-sd}/s$ and $\|Q\|\|P\|\operatorname{erfc}(\sqrt s\,d)$.
- For a nonzero finite complex Borel measure on $[0,1]$, the limsup of the $n$-th roots of the moduli of its moments is the top of its support.
- Sampled Laplace and Gaussian transforms of a bounded continuous function along an arithmetic progression recover the end of its initial interval of vanishing.
- $W(d)=0$ when $0<d<\infty$.
- The lacunary examples with rank-one projections whose resolvent (or heat) transfers vanish at every $s=2^j-1$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Gaussian integral](../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149, for the abstract wave equation and the convention that the cosine of $r\sqrt A$ carries the initial displacement. The main result is derived here.
