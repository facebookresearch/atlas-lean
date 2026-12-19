# Exponential failure bound for geometric RRT

Fix geometric RRT in dimension $d\ge 1$ with free set $F\subseteq[0,1]^d$, start $s\in F$,
goal $G=B_g(t)\subseteq F$ and steering distance $\eta>0$, where $g>0$.
Suppose a continuous path of finite Euclidean length joins $s$ to $t$ in $F$ with positive clearance:
for some $c>0$, the open ball of radius $c$ about every point of the path lies in $F$.

Let $V_k$ be the vertex positions after $k$ independent uniform samples from $[0,1]^d$.
With the goal-hit events taken to be measurable, there are constants $a,b>0$, independent of $k$, such that

$$
\Pr(V_k\cap G=\varnothing)\le a e^{-bk}\qquad\text{for every integer }k\ge 0.
$$

This is probabilistic completeness for the ball goal: the probability of reaching $G$ tends to one.
The root counts, including when $s=t$.

## Depends on

- [Geometric RRT with uniform cube samples](geometric-rrt.md)
- [Region Problem](../../../not-yet-classified/robust-feasibility/region-problem.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solution of a path problem](../configuration-spaces-for-motion-planning/is-solution.md)
- [Robustly feasible path problem](../planner-completeness-notions/robustly-feasible.md)
- [Is Robust Path](../../../not-yet-classified/robust-feasibility/is-robust-path.md)
- [Path Length](../../../not-yet-classified/robust-feasibility/path-length.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Clearance balls along a geometric RRT path](geometric-rrt-clearance-balls.md)
- Finite subdivision of a closed interval subordinate to an open cover.
- [Binomial bound for failure of geometric RRT](geometric-rrt-binomial-bound.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Hoeffding lower-tail bound for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-binomial-lower-tail.md)

## Related topics

- [Probabilistically complete planner](../planner-completeness-notions/probabilistically-complete.md) treats point goals and also requires soundness and measurability for every problem.

## Sources

- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2) (31 May 2022, version read), §III.A and §III.B, pp. 2–4, Algorithm 1 and Theorem 1 (geometric problem, hypotheses and bound). The corrigendum note on p. 1 concerns the kinodynamic Lemma 3 and proof of Theorem 2. Journal edition: [IEEE Robotics and Automation Letters 4(2), 2019](https://doi.org/10.1109/LRA.2018.2888947) (not read; unverified).
- S. Karaman and E. Frazzoli, *Sampling-based Algorithms for Optimal Motion Planning*, [arXiv:1105.1186v1](https://arxiv.org/pdf/1105.1186v1) (5 May 2011, version read), §3.1, p. 10, Algorithm 3, p. 13 and §4.1, Theorem 16, p. 17. They use free-space samples rather than whole-cube samples and attribute Theorem 16 to S. M. LaValle and J. J. Kuffner, *Randomized Kinodynamic Planning*, The International Journal of Robotics Research 20(5), 2001 (not read; unverified). Karaman and Frazzoli's journal edition: [The International Journal of Robotics Research 30(7), 2011](https://doi.org/10.1177/0278364911406761) (not read; unverified).
- Interval subdivision: [Mathlib, `exists_monotone_Icc_subset_open_cover_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UnitInterval.lean#L471-L481).
