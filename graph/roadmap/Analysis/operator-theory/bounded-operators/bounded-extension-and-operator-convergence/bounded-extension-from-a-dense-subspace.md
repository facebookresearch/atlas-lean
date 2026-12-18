# Unique bounded extension of a bounded linear map from a dense subspace

Let $X$ be a normed space and $Y$ a Banach space, that is, a normed space that is complete for the metric $d(y, y') = \|y - y'\|$, both over the same field $\mathbb{R}$ or $\mathbb{C}$. Let $M \subseteq X$ be a dense linear subspace: every point of $X$ is the limit of a sequence of points of $M$. Let $T \colon M \to Y$ be a bounded linear map, where $M$ carries the norm of $X$, and let $\|T\| = \sup\{\|Tx\| : x \in M,\ \|x\| \le 1\}$ be its operator norm.

Then there is exactly one bounded linear map $\overline{T} \colon X \to Y$ such that $\overline{T}x = Tx$ for every $x \in M$. Moreover, $\|\overline{T}\| = \|T\|$.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../bounded-linear-operator.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md): completeness for the distance induced by the norm.
- [Submodule](../../../../Algebra/modules/submodule.md): a subspace over the scalar field.
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md): density of the domain in the norm topology.

## Proof depends on

- [A map between seminormed spaces is linear and continuous if and only if it is linear and bounded](../bounded-linear-maps/bounded-iff-continuous.md): uniqueness compares two bounded extensions through their continuity.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), Theorem 5.19 (bounded linear transformation), §5.2, pp. 100–101, the closed-unit-ball formula (5.3) for the operator norm, §5.2, p. 95, with the definition of a Banach space, Definition 5.1, §5.1, p. 91, in the [authors' chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf).
