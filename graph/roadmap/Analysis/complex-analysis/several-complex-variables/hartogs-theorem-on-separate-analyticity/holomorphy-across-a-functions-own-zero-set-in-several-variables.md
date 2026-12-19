# Holomorphy across a function’s own zero set in several variables

Let $U\subseteq\mathbb C^n$ be open and let $f:U\to\mathbb C$ be continuous. If $f$ is holomorphic on $\{z\in U:f(z)\ne0\}$, then $f$ is holomorphic on all of $U$. The exceptional set here is the zero set of the same function, not an arbitrary closed set. No discreteness or size condition is imposed on it.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity is assumed on all of $U$, so the nonzero locus is open.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): on each indicated open set holomorphic means complex differentiable throughout.

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): restrict to a coordinate line. Its intersection with $U$ is open in the line; the slice is continuous there and holomorphic wherever it is nonzero. The one-variable theorem gives holomorphy on the whole slice, including slices that vanish identically.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): continuity gives boundedness locally: the image of a small closed ball inside $U$ is compact.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): closed balls in finite-dimensional complex space are compact, and a compact subset of the target plane is bounded. Local boundedness together with separate holomorphy is Lebl’s criterion for holomorphy on an open set.
- [Radó’s theorem on holomorphy across the zero set](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/upper-circle-means-and-removal-on-the-zero-set/holomorphy-across-the-zero-set.md): apply the planar theorem to each coordinate slice, whose nonzero locus is exactly where the slice is assumed holomorphic.
- [Osgood's lemma on open subsets of complex coordinate space](osgood-lemma-on-open-subsets-of-complex-coordinate-space.md): local boundedness and holomorphy on every coordinate slice give complex Fréchet differentiability on the whole open set.

## Related topics

- [Hartogs' theorem on separate analyticity](hartogs-separate-analyticity.md): the linked version of Hartogs assumes separate holomorphy on the whole space. The present assertion is local on an arbitrary open set, and continuity is given.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=88), v4.5 (December 9, 2026), §2.4, Theorem 2.4.12 (Radó), printed pp. 88–89. The statement is for several variables. Lebl proves the planar case; the reduction to it is posed as an exercise in [Exercise 2.4.31, p. 89](https://www.jirka.org/scv/scv.pdf#page=89). For local boundedness and separate holomorphy see [Definition 1.1.2, p. 14](https://www.jirka.org/scv/scv.pdf#page=14).
