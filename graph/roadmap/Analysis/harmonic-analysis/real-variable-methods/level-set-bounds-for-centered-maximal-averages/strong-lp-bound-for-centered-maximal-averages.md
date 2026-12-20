# Strong $L^p$ bound for centered maximal averages

For a real locally Lebesgue-integrable $f$ on $\mathbb R^n$, $n\ge1$, write $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$, using open balls centered at $x$.

For $1<p<\infty$, every $f\in L^p(\mathbb R^n)$ satisfies $Mf\in L^p(\mathbb R^n)$ and

$$
\|Mf\|_{L^p(\mathbb R^n)}\le C(n,p)\,\|f\|_{L^p(\mathbb R^n)}.
$$

The constant is independent of $f$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the supremum ranges over balls centered at the point of evaluation.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volumes and integrals are for Lebesgue measure in Euclidean space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm and integrability hypotheses are with respect to this measure.

## Proof depends on

- [Essential supremum bound for centered maximal averages](essential-supremum-bound-for-centered-maximal-averages.md): at each $\lambda>0$ split off the part with $|f|\le\lambda/2$; this part has maximal function at most $\lambda/2$.
- [Weak type one bound for centered maximal averages](weak-type-one-bound-for-centered-maximal-averages.md): the part $g=f\mathbf 1_{\{|f|>\lambda/2\}}$ is integrable since $|g|\le (\lambda/2)^{1-p}|f|^p$. Subadditivity of ball averages gives $\{Mf>\lambda\}\subseteq\{Mg>\lambda/2\}$, whose measure is bounded by $2C(n)\|g\|_1/\lambda$. The same bound and $\|g\|_1\le(\lambda/2)^{1-p}\|f\|_p^p$ show that $Mf$ is finite almost everywhere by letting $\lambda$ increase to infinity.
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md): the measurable maximal function is finite almost everywhere by the preceding estimate, so take a real representative on the null exceptional set. For each fixed $x$, strict and non-strict level indicators differ at most at the one height $\lambda=Mf(x)$; integrating first in height and then using Tonelli gives the same layer integral.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): interchanging the nonnegative integrals leaves $|f(y)|\int_0^{2|f(y)|}\lambda^{p-2}\,d\lambda$, a constant multiple of $|f(y)|^p$ because $p>1$. The [Derivatives and integrals of power laws](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md) with exponent $p-2>-1$ give the inner integral after rescaling to the unit interval.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=125), Department of Mathematics, Aalto University, 2026, §5.1, finite-exponent part of Theorem 5.3(2), printed p. 122.
- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=47), Department of Mathematics, Aalto University, 2026, §2.2, Lemma 2.20 and Theorem 2.22, pp. 44–45. The proof of Theorem 2.22 uses subadditivity of the maximal operator, stated in Lemma 2.7(2), with proof posed as an exercise in §2.2, pp. 37–38; here the needed inclusion follows directly by splitting the input inside each ball average.

## Related topics

- [Essential supremum bound for centered maximal averages](essential-supremum-bound-for-centered-maximal-averages.md): the infinite-exponent case has the pointwise bound with constant one.
- [$L^p$ bound for the dyadic maximal function](../dyadic-maximal-function/lintegral-rpow-dyadic-maximal-function-l.md): the dyadic estimate on the line has a different operator and constant.
