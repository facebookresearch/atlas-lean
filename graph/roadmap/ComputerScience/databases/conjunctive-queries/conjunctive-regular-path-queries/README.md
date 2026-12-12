# Conjunctive regular path queries

Conjunctive regular path queries over graph databases under standard and injective (simple-path) semantics, and the decidability of their containment.

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)

## Testing containment on expansions

Under atom-injective semantics, paths for different atoms may meet. The containment test must therefore allow identifications between variables of an ordinary expansion, while retaining all distinctions required within each atom.

- [Expansion profiles of a conjunctive regular path query](crpq-expansion-profiles.md)
- [Atom-injective homomorphisms of expansions](atom-injective-homomorphisms-of-expansions.md)
- [Atom-injective expansions of a conjunctive regular path query](atom-injective-quotients-of-expansions.md)
- [Atom-injective evaluation by ordinary expansions](atom-injective-evaluation-by-ordinary-expansions.md)
- [Factoring an atom-injective match through a quotient expansion](factoring-atom-injective-matches.md)
- [Atom-injective evaluation by quotient expansions](atom-injective-evaluation-by-quotient-expansions.md)
- [Characterizing atom-injective containment by expansions](atom-injective-containment-by-expansions.md)

## Why atom-injective containment is undecidable

A Post correspondence solution gives a counterexample to containment, not a witness of containment. The left query encodes a choice of tiles. Two tests detect defects in that choice, and a single query with finite languages detects the same defects on expansions of the left query.

- [The left query of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md)
- [Forbidden labels for the four synchronization tests](forbidden-labels-for-the-four-synchronization-tests.md)
- [Encoding Post correspondence by path and cycle tests](post-correspondence-by-path-and-cycle-tests.md)
- [Simulating the path and cycle tests by one finite-language query](simulating-the-path-and-cycle-tests-by-one-query.md)
- [Undecidability of atom-injective CRPQ containment](undecidability-of-atom-injective-containment.md)

For comparison, unrestricted CRPQ containment under **standard** semantics is EXPSPACE-complete. Under **query-injective** semantics it is PSPACE-complete. See Figueira and Romero, [PODS 2023](https://doi.org/10.1145/3584372.3588664), [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Theorem 4.1 and Figure 1; Theorem 5.1 supplies the query-injective upper bound.

## Path queries under existential rules

- [Regular path query entailment under existential rules](regular-path-queries-under-existential-rules.md)
- [Regular path query entailment under finite-unification-set rulesets is undecidable](rpq-entailment-under-fus-rulesets.md)
