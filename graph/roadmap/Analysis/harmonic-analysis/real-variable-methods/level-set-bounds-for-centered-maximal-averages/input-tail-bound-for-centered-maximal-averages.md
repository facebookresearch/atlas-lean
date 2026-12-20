# Input-tail bound for centered maximal averages

For a real locally Lebesgue-integrable $f$ on $\mathbb R^n$, $n\ge1$, write $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$, using open balls centered at $x$.

For $1\le p<\infty$, there exists a finite $C(n,p)$ such that for all $f\in L^p(\mathbb R^n)$ and every $\lambda>0$,

$$
\bigl|\{x\in\mathbb R^n : Mf(x)>\lambda\}\bigr|\le\frac{C(n,p)}{\lambda^p}\int_{\{y:\,|f(y)|>\lambda/2\}}|f(y)|^p\,dy.
$$

The integral is restricted by a level of the original input, not by a level of its maximal function.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the supremum ranges over balls centered at the point of evaluation.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volumes and integrals are for Lebesgue measure in Euclidean space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm and integrability hypotheses are with respect to this measure.

## Proof depends on

- [Essential supremum bound for centered maximal averages](essential-supremum-bound-for-centered-maximal-averages.md): the input truncated to $|f|\le\lambda/2$ has maximal function at most $\lambda/2$.
- [Weak type one bound for centered maximal averages](weak-type-one-bound-for-centered-maximal-averages.md): apply the weak bound at $\lambda/2$ to the complementary input. Every ball witnessing $Mf>\lambda$ witnesses that its high part has average above $\lambda/2$.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): on the input tail, $|f|\le(\lambda/2)^{1-p}|f|^p$; this both ensures its integrability and gives the stated power of $\lambda$.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=159), Department of Mathematics, Aalto University, 2026, §5.6, Remark 5.62, printed p. 156; §5.1, Definition 5.1, p. 121.
- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=48), Department of Mathematics, Aalto University, 2026, §2.2, proof of Theorem 2.22, p. 45, for the split at half the threshold and the weak estimate for the high part.

## Related topics

- [Weak type (1,1) of the dyadic maximal function, localized form](../dyadic-maximal-function/mul-volume-lt-dyadic-maximal-function-le.md): the localized dyadic estimate restricts its integral by the output level set; the level here is on the input.
