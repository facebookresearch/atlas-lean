# Weak type one bound for centered maximal averages

For a real locally Lebesgue-integrable $f$ on $\mathbb R^n$, $n\ge1$, write $Mf(x)=\sup_{r>0}|B(x,r)|^{-1}\int_{B(x,r)}|f(y)|\,dy$, using open balls centered at $x$.

There is a finite constant $C(n)$ such that for all $f\in L^1(\mathbb R^n)$ and all $\lambda>0$,

$$
\bigl|\{x\in\mathbb R^n : Mf(x)>\lambda\}\bigr|\le\frac{C(n)}{\lambda}\int_{\mathbb R^n}|f(y)|\,dy.
$$

The bars around the set denote Lebesgue measure. This is a weak $L^1$ estimate, not integrability of $Mf$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the supremum ranges over balls centered at the point of evaluation.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volumes and integrals are for Lebesgue measure in Euclidean space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm and integrability hypotheses are with respect to this measure.

## Proof depends on

- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): choose a witnessing ball at each point of the strict superlevel set inside $B(0,k)$. Its volume is at most $\|f\|_1/\lambda$, so the radii are uniformly bounded; the centers are bounded too, hence the union is bounded. After selecting disjoint balls whose fivefold dilates cover these points, subadditivity bounds the covered volume by the sum of the dilated volumes.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): dilation about a ball's center by five has determinant $5^n$, so the enlarged ball has $5^n$ times its original Lebesgue volume.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): sum the input masses on the disjoint selected balls, using the increasing finite unions. The sum is at most $\|f\|_1$.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): let $k$ tend to infinity to recover the entire superlevel set. It is open: a witnessing ball can have its radius enlarged slightly while its original mass still exceeds $\lambda$ times the enlarged volume; nearby centers with the enlarged radius contain the original ball.

## Expansion

Attach the countable disjoint selection of open balls whose fivefold dilates cover the original bounded union, as used in Kinnunen, *Real Analysis*, Theorem 2.15, pp. 41–42, and the proof of Theorem 2.17, pp. 43–44.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=125), Department of Mathematics, Aalto University, 2026, §5.1, Theorem 5.3(1), printed p. 122.
- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=46), Department of Mathematics, Aalto University, 2026, §2.2, Theorem 2.17 and proof, pp. 43–44; §2.1, Lemma 2.5, p. 36, and §2.2, Theorem 2.15, pp. 41–42.
- For the covering argument at the Mathlib pin: [`Vitali.exists_disjoint_subfamily_covering_enlargement_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Vitali.lean#L198 "Vitali.exists_disjoint_subfamily_covering_enlargement_ball") selects disjoint open balls whose dilates cover the original family; [`Set.PairwiseDisjoint.countable_of_isOpen`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Bases.lean#L488 "Set.PairwiseDisjoint.countable_of_isOpen") gives countability for the nonempty selected balls. The dilation factor in their volumes follows from [`EuclideanSpace.volume_ball`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean#L308 "EuclideanSpace.volume_ball").

## Related topics

- [Weak type (1,1) of the dyadic maximal function](../dyadic-maximal-function/dyadic-maximal-function-mul-volume-le-li.md): the one-dimensional dyadic weak inequality does not quantify over all centered Euclidean balls.
- [The maximal function of a singular measure is infinite almost everywhere for that measure](../../../../MeasureTheory/real-functions/hardy-littlewood-maximal-function/maximal-function-of-a-singular-measure/measure-set-of-maximal-function-lt-top-e.md): a centered ball ratio for a singular measure uses the same geometry but the divergence conclusion has a different hypothesis.
