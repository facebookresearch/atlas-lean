# Essential supremum bound for centered maximal averages

For a real locally Lebesgue-integrable $f$ on $\mathbb R^n$, $n\ge1$, write $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$, using open balls centered at $x$.

If $f\in L^\infty(\mathbb R^n)$, then $Mf(x)\le\|f\|_{L^\infty}$ for every $x\in\mathbb R^n$. In particular $Mf\in L^\infty(\mathbb R^n)$ and $\|Mf\|_{L^\infty}\le\|f\|_{L^\infty}$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the supremum ranges over balls centered at the point of evaluation.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volumes and integrals are for Lebesgue measure in Euclidean space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm and integrability hypotheses are with respect to this measure.
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): use the essential supremum of the absolute value of the input.

## Proof depends on

- [Pointwise bound by the essential supremum norm](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/ae-norm-le-e-lp-norm-top.md): regard the real input as complex-valued; the bound on the input holds almost everywhere, although the bound on its maximal averages holds everywhere.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): the almost-everywhere bound for $|f|$ can be integrated on every ball, even if the input exceeds its essential bound at the center.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral of the constant bound on a ball equals that bound times the volume; dividing by the volume and taking the supremum gives the result. For measurability, if an average exceeds a nonnegative height, enlarge its radius slightly so the original mass still exceeds that height times the larger volume. The larger balls at all sufficiently nearby centers contain the original ball; thus every strict superlevel set is open.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=124), Department of Mathematics, Aalto University, 2026, §5.1, Lemma 5.2, printed pp. 121–122.
- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=41), Department of Mathematics, Aalto University, 2026, §2.2, Lemma 2.9, pp. 38–39. For openness of the superlevel sets of a locally integrable input, see §2.1, Lemma 2.5, p. 36.

## Related topics

- [Dyadic maximal function](../dyadic-maximal-function/dyadic-maximal-function.md): nested dyadic intervals are a different family of averaging sets.
