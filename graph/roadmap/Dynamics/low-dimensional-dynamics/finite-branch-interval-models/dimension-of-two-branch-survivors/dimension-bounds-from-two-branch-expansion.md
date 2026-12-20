# Hausdorff dimension bounds from expansion on two separated interval branches

Let $F:I\to I$ be a $C^1$ map of a real interval. Suppose $I_0,I_1\subset I$ are nonempty disjoint compact intervals and each image $F(I_i)$ contains $I_0\cup I_1$. Assume $1<\alpha\le |F'(x)|\le\beta$ on both intervals. Let $K$ consist of the points whose iterates, including the starting point, stay in $I_0\cup I_1$. Then its Hausdorff dimension in the Euclidean metric satisfies

$$\frac{\log 2}{\log\beta}\ \le\ \dim_H K\ \le\ \frac{\log 2}{\log\alpha}.$$

Here $\dim_H K=\inf\{s\ge0:\mathcal H^s(K)=0\}$, where $\mathcal H^s$ is Hausdorff measure. In particular, if $\alpha>2$, then the dimension is strictly between zero and one. No constant slope on a branch is required.

## Related topics

- [Moran's equality for affine-symmetric iterated function systems](../../../../MeasureTheory/geometric-measure-theory/hausdorff-dimension-of-self-similar-sets/moran-equality-affine.md): for affine similarities with one common contraction factor and the open set condition there is an exact dimension formula; unequal bounds on the derivatives of nonlinear branches instead give the two inequalities above.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=323), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §11.7, Theorem 11.23, (11.58)–(11.60), pp. 312–313; the covering and separation argument is in §§11.6–11.7, pp. 309–312. Compare the pinned Mathlib implications from [finite Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L124 "dimH_le_of_hausdorffMeasure_ne_top") and [positive Hausdorff measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDimension.lean#L143 "le_dimH_of_hausdorffMeasure_ne_zero").
