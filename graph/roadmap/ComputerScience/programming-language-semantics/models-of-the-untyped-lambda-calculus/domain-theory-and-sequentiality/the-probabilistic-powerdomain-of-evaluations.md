# Jones–Plotkin: the probabilistic powerdomain

Probabilistic choice has a domain-theoretic model: the continuous valuations on a domain, ordered pointwise, form a domain again and carry a monad structure.

**Theorem (Jones and Plotkin, 1989).** Let $D$ be a directed complete partial order and let a continuous valuation be a map $\nu$ from the Scott-open sets of $D$ to the unit interval that is strict, monotone, modular (that is, $\nu(U) + \nu(V) = \nu(U \cup V) + \nu(U \cap V)$) and continuous on directed unions. Order valuations pointwise. Then the set $V(D)$ of continuous valuations with total mass at most one is a directed complete partial order, it is a continuous domain whenever $D$ is continuous, and $V$ extends to a monad on the category of continuous domains and Scott-continuous functions, with unit the point valuation and multiplication given by integration. The splitting lemma, stating that a valuation below a finite sum of point valuations decomposes accordingly, is the key structural property used for computational adequacy of probabilistic languages.

## Expansion

A formalization needs Scott-open sets, continuous valuations with the modularity law, and the directed completeness of the valuation order. Continuity of $V(D)$ for continuous $D$ requires exhibiting a basis of simple valuations (finite sums of point masses with rational weights) and proving the way-below characterization for them, which is where the splitting lemma is used.

The monad structure needs integration of a continuous function against a continuous valuation, with the usual monad laws proved by reducing to simple valuations and passing to suprema.

Key unstated prerequisites needed before this node is ready for formalization:

- Continuous valuations on a dcpo with strictness, monotonicity, modularity and continuity.
- Simple valuations as a basis and the splitting lemma characterizing the way-below relation.
- Integration against a valuation and the verification of the monad laws.

## Depends on

- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)
- [Scott's way-below relation](../../../../Order/fixed-points-domain-theory/continuous-lattices/way-below.md)

## Proof depends on

- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)
- [Kleene's fixed-point theorem for pointed dcpos](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/map-i-sup-iterate-bot.md)
- [Scott's way-below relation](../../../../Order/fixed-points-domain-theory/continuous-lattices/way-below.md)

## Sources

- C. Jones and G. D. Plotkin, A probabilistic powerdomain of evaluations, Proceedings of the 4th IEEE Symposium on Logic in Computer Science (1989), 186–195, [https://doi.org/10.1109/lics.1989.39173](https://doi.org/10.1109/lics.1989.39173) (main theorems).
