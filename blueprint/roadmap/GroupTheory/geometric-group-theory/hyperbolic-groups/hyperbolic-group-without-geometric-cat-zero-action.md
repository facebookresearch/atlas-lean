# A word-hyperbolic group with no geometric CAT(0) action, as a statement

This is the statement that there exist a finite simplicial complex $K$, a point $x$ in its barycentric realization, and $C\ge0$ such that $|K|$ is connected and all its homotopy groups in degrees $\ge2$ at $x$ are trivial. Every closed edge loop admitting a combinatorial disk has a disk using at most $C$ times its edge length noncollapsed triangles: insertion/removal of stutters and spurs has cost zero and each noncollapsed triangle move costs one.

The group $G=\pi_1(|K|,x)$ is word-hyperbolic for the four-point word-distance inequality of some finite generating set but has no proper cocompact isometric action on any nonempty proper complete geodesic CAT(0) space. No finite simplicial complex homotopy equivalent to $|K|$ admits a topology-compatible geodesic metric with each point having an open ball satisfying CAT($-1$) (the cosh midpoint comparison). No bound on the dimension of $K$ and no locally CAT(0) exclusion are asserted.

The OpenAI preprint cited below gives its own account of the question whether every hyperbolic group admits a geometric action on a proper CAT(0) space: it traces it to Gromov's work on hyperbolic groups, records the CAT($-1$) question as a problem in Baumslag, Myasnikov and Shpilrain's 1999 problem list, and writes that "Both the CAT(−1) and CAT(0) questions appear as open problems in Stark's 2025 survey". An example has been claimed in that preprint, "A hyperbolic group with no geometric CAT(0) action" (25 September 2026).

## Depends on

- [CAT(0) four-point comparison](../../../Geometry/metric-geometry/cat-0-spaces/is-cat0-four-point.md)
- [Word-hyperbolicity model](is-hyperbolic.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.HyperbolicObstruction.main` in the challenge file [lean/ComparatorChallenges/HyperbolicObstruction.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperbolicObstruction.lean#L145-L154), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HyperbolicObstruction.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- OpenAI, *A hyperbolic group with no geometric CAT(0) action* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-hyperbolic-group-with-no-geometric-CAT0-action-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
