# Hausdorff dimension bounds from expansion on two separated interval branches

Let $F:I\to I$ be a $C^1$ map of a real interval. Suppose $I_0,I_1\subset I$ are disjoint compact intervals and each image $F(I_i)$ contains $I_0\cup I_1$. Assume $1<\alpha\le |F'(x)|\le\beta$ on both intervals. Let $K$ consist of the points whose iterates, including the starting point, stay in $I_0\cup I_1$. Then its Hausdorff dimension in the Euclidean metric satisfies

$$\frac{\log 2}{\log\beta}\ \le\ \dim_H K\ \le\ \frac{\log 2}{\log\alpha}.$$

Here $\dim_H$ is the critical exponent of Hausdorff measure. In particular, if $\alpha>2$, then the dimension is strictly between zero and one. No constant slope on a branch is required.

## Depends on

- [Forward orbit](../../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): each branch is monotone and its inverse scales distances by factors between $1/\beta$ and $1/\alpha$. Hence the $2^n$ intervals specified by $n$ branch visits have lengths at most $\max_i |I_i|\alpha^{-(n-1)}$. Two different such intervals are separated by at least $g\beta^{-(n-1)}$, where $g>0$ is the gap between the first two branches: apply the lower inverse bound along their common prefix.
- [Hausdorff measure](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md): the level-$n$ cover has bounded sum of diameter powers for $s=\log 2/\log\alpha$, since $2\alpha^{-s}=1$. Its mesh tends to zero, giving the upper bound.
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md): for the lower bound use a finite open interval cover of the compact survivor, with lengths $0<r<g$. Choose $k$ for each length by $g\beta^{-k}\le r<g\beta^{-(k-1)}$. Such an interval meets at most one level-$k$ interval, hence at most $2^{N-k}$ level-$N$ intervals for $N\ge k$. Each of the $2^N$ intervals contains a survivor by nested compactness. Taking $N$ at least all the chosen depths gives $1\le\sum 2^{-k}\le\sum(r/g)^{\log 2/\log\beta}$. Arbitrary small-diameter covers in the line may be enclosed in open intervals with arbitrarily small increases in their diameter-power sum.

## Related topics

- [Moran's equality for affine-symmetric iterated function systems](../../../../MeasureTheory/geometric-measure-theory/hausdorff-dimension-of-self-similar-sets/moran-equality-affine.md): for affine similarities with one common contraction factor and the open set condition there is an exact dimension formula; unequal bounds on the derivatives of nonlinear branches instead give the two inequalities above.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §11.7, Theorem 11.23, (11.58)–(11.60), pp. 312–313; the covering and separation argument is in §§11.6–11.7, pp. 309–312. Compare the pinned Mathlib implications from [finite Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L124 "dimH_le_of_hausdorffMeasure_ne_top") and [positive Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L143 "le_dimH_of_hausdorffMeasure_ne_zero").
