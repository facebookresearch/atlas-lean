# Geometric RRT with uniform cube samples

Let $d$ be a positive integer and $F$ the free set in the Euclidean cube $[0,1]^d$.
Fix a start $s\in F$, a goal $G=B_g(t)\subseteq F$ with $g>0$, and a steering distance $\eta>0$.
Here $B_r(x)=\{y\in\mathbb R^d:\|y-x\|_2<r\}$.

The geometric rapidly exploring random tree (RRT) starts with just the root $s$.
Each iteration uses a fresh independent sample $q$ with the uniform law on the **whole cube**
(Lebesgue measure restricted to the cube). Choose a tree vertex $u$ minimizing $\|q-u\|_2$.
The steering rule returns a point $z$ of the segment $[u,q]$ with $\|z-u\|_2\le\eta$;
it returns $q$ itself when $\|q-u\|_2\le\eta$.
If $[u,z]\subseteq F$, attach a vertex at $z$ as a child of $u$; otherwise leave the tree unchanged.

Write $V_k$ for the vertex positions after $k\ge 0$ iterations, including the root.
The failure event at step $k$ is $V_k\cap G=\varnothing$.

## Depends on

- [Region Problem](../robust-feasibility/region-problem.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Sources

- M. Kleinbort, K. Solovey, Z. Littlefield, K. E. Bekris and D. Halperin, *Probabilistic completeness of RRT for geometric and kinodynamic planning with forward propagation*, [arXiv:1809.07051v2](https://arxiv.org/pdf/1809.07051v2) (31 May 2022, version read), §III.A, pp. 2–3, Algorithm 1 (problem and update); §III.B, pp. 3–4, end of the proof of Lemma 1 (steering within range) and proof of Theorem 1 (sampling and failure). Journal edition: [IEEE Robotics and Automation Letters 4(2), 2019](https://doi.org/10.1109/LRA.2018.2888947) (not read; unverified).
