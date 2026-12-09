# Attainment of the maximum barrier deficit

Let $G$ be a finite loopless multigraph with labelled edges, an even number of vertices, and at least one perfect matching. On its perfect-matching polytope $P$, write $F(y)=-\sum_e y_e\log y_e$ and let $H(y)$ be the supremum of the entropies of matching laws with marginals $y$. Logarithms are natural, with $0\log 0=0$. For a real parameter $m$, set

$$
D_m(y)=F(y)-H(y)-8m\bigl(1-\exp(-F(y)/m)\bigr).
$$

At $m=0$ the correction term is zero (division by zero is taken as zero). There exists $x\in P$ such that $D_m(y)\le D_m(x)$ for every $y\in P$. The parameter need not equal half the number of vertices for this attainment result.

## Depends on

- [Labelled Perfect Matching Polytope](../labelled-perfect-matching-polytope.md)

## Proof depends on

- [Lower semicontinuity of matching entropy at the boundary](boundary-semicontinuity.md)

## Proof sketch

The polytope is the continuous image of the matching-law simplex under the marginal map, and a perfect matching supplies a point in it. The part of $D_m$ depending only on $F$ is continuous. Subtracting the lower semicontinuous $H$ gives an upper semicontinuous function on a nonempty compact set, so its maximum is attained.

## Sources

- [The barrier](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Calculus.lean#L107-L108) and [the deficit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/SecondVariation.lean#L18-L19).
- [Compactness of the matching polytope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Basic.lean#L105-L112); [upper semicontinuity and `entropyDefect_attains_max`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Continuity.lean#L62-L77).
