# Global nonintegrability of nonzero maximal averages

Let $n\ge1$ and let $f$ be Lebesgue measurable and locally integrable on $\mathbb R^n$, meaning that $|f|$ has finite integral on compact subsets. Write $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$, with open Euclidean balls centered at $x$. If $Mf\in L^1(\mathbb R^n)$, then $f=0$ almost everywhere. In particular, no nonzero $L^1$ class has an integrable centered maximal function on all of $\mathbb R^n$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): integrability refers to the Lebesgue $L^1$ norm.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): vanishing is asserted up to a Lebesgue-null set.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the averaging balls have their center at the evaluation point.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the normalization is the ordinary Euclidean volume of the ball.

## Proof depends on

- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): if $f$ is not zero almost everywhere, some ball $B(0,r)$ has positive absolute input mass.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md): for $|x|\ge r$ the triangle inequality gives $B(0,r)\subseteq B(x,2|x|)$. The average on the larger ball bounds $Mf(x)$ from below by a positive constant times $|x|^{-n}$, which is not integrable on the exterior.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): translation and dilation of the unit ball give $|B(x,2|x|)|=(2|x|)^n |B(0,1)|$ for $x\ne0$, producing the power in the lower bound.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the absolute masses of the increasing balls $B(0,k)$ exhaust the total absolute mass, so a nonzero input has positive mass on at least one such ball.

## Expansion

Attach the exterior nonintegrability of the radial power used in Remark 2.11, p. 39, after comparison with the mass of a fixed ball.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=42), Department of Mathematics, Aalto University, 2026, §2.2, Remark 2.11 and its proof, printed p. 39. The centered operator is Definition 2.1, pp. 33–34.
- Pinned Mathlib supplies [the radial integrability criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L256) and [nonintegrability of the reciprocal on a positive ray](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/NonIntegrable.lean#L219). Applied to the exterior cutoff, the radial weight reduces to a reciprocal. These are inputs to the tail step, not a maximal-function theorem.
