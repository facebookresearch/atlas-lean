# Nielsen–Plotkin–Winskel: event structures, occurrence nets and prime algebraic domains

Three descriptions of concurrency agree: prime event structures, occurrence nets and coherent prime algebraic domains determine one another, with configurations as the common currency.

**Theorem (Nielsen, Plotkin and Winskel, 1981).** Let a prime event structure be a set of events with a partial order of causal dependence that is finitary (each event has finitely many predecessors) and a symmetric irreflexive conflict relation that is hereditary with respect to the order. Its configurations are the conflict-free downward-closed sets of events, ordered by inclusion. Then the configurations of a prime event structure form a coherent prime algebraic domain, every coherent prime algebraic domain arises in this way from an event structure that is unique up to isomorphism, and these constructions extend to an equivalence between the category of prime event structures and the category of such domains; occurrence nets give a third equivalent presentation, with the unfolding of a safe net producing the corresponding event structure.

## Expansion

A formalization needs prime event structures, their configurations, prime algebraicity and coherence of the resulting partial order, and the inverse construction taking the complete primes of a domain as events with causal order given by the domain order and conflict by incompatibility.

The equivalence of categories requires identifying the morphisms on both sides (partial functions on events preserving configurations, and stable continuous maps preserving the relevant structure) and checking functoriality and naturality; the occurrence net part needs the unfolding construction with its universal property.

Key unstated prerequisites needed before this node is ready for formalization:

- Prime event structures, configurations, and the coherence and prime algebraicity of the configuration domain.
- Recovery of an event structure from the complete primes of a coherent prime algebraic domain.
- The unfolding of a safe net into an occurrence net and the comparison with event structures.

## Depends on

- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)
- [Scott's way-below relation](../../../../Order/fixed-points-domain-theory/continuous-lattices/way-below.md)

## Proof depends on

- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)
- [Scott's way-below relation](../../../../Order/fixed-points-domain-theory/continuous-lattices/way-below.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- M. Nielsen, G. Plotkin and G. Winskel, Petri nets, event structures and domains, part I, Theoretical Computer Science 13(1) (1981), 85–108, [https://doi.org/10.1016/0304-3975(81)90112-2](https://doi.org/10.1016/0304-3975(81)90112-2) (main theorems).
