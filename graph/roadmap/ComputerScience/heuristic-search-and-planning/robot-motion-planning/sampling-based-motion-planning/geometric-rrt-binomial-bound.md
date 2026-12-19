# Binomial bound for failure of geometric RRT

Fix a sequence $D_0,\ldots,D_m$ of clearance balls along a geometric RRT path in $[0,1]^d$,
from the start to the centre of the goal ball $G$. Write $p$ for the common $d$-dimensional Lebesgue volume of the $D_i$.
For an integer $k\ge 0$, let $V_k$ be the vertex positions after $k$ independent uniform cube samples.
Let $X_k$ have the binomial law with $k$ trials and success probability $p$.

Taking $V_k\cap G=\varnothing$ to be a measurable event,

$$
\Pr(V_k\cap G=\varnothing)\le \Pr(X_k<m).
$$

The comparison counts hits, not insertions into the tree. Sample number $t$ is a hit if it lands in $D_{j+1}$, where $j<m$ is the largest index such that the tree built from the earlier samples has a vertex in $D_j$, or in $D_m$ once the tree has a vertex there.
The target ball depends on the earlier samples, yet each hit has conditional probability exactly $p$ given them.
The $k$ hit indicators are therefore independent with parameter $p$, and their sum has the law of $X_k$.
The number of hits made before the tree reaches $D_m$ is at most $m$ and is not itself binomial; the bound compares failure with fewer than $m$ hits among all $k$ indicators.
The threshold $m$ excludes the initial ball. For $m=0$ the right side is zero.

## Depends on

- [Geometric RRT with uniform cube samples](geometric-rrt.md)
- [Clearance balls along a geometric RRT path](geometric-rrt-clearance-balls.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Binomial law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)

## Proof depends on

- [A geometric RRT step into the next clearance ball](geometric-rrt-ball-step.md)
- [Bernoulli random variable](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Sources

- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2) (31 May 2022, version read), §III.B, proof of Theorem 1, pp. 3–4, Figure 2 and the first equality for the lower tail (volume, trials and failure comparison). Journal edition: [IEEE Robotics and Automation Letters 4(2), 2019](https://doi.org/10.1109/LRA.2018.2888947) (not read; unverified).
