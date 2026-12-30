# Atom-injective answers from path expansions

Let $Q$ be a conjunctive regular path query and $G=(V,E)$ a finite graph database over the same finite alphabet. Let $\bar a$ be a tuple of vertices of the arity of $Q$. Then $\bar a$ is an atom-injective answer to $Q$ on $G$ if and only if some expansion $P$ of $Q$ admits a map from its variables to $V$ with these properties:

- Each labelled edge atom maps to an edge of $G$ with that label, and the free tuple maps to $\bar a$ in order.
- For each original atom expanded by a nonempty word, the map is injective on the set of variables in its entire replacement path.

Contract the endpoints of all atoms assigned the empty word before taking these sets. Use the variables in the remaining paths or the free tuple. If the two endpoints of a replacement path are now the same variable it is counted only once. Distinct paths need not have disjoint images.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansions and atom-injective expansions of a CRPQ](expansions-of-a-crpq.md)
- [Homomorphisms of conjunctive queries](../cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md): use the edge atoms and the distinguished tuple, without constants.

## Proof depends on

None.

## Expansion

Check Proposition 2.3 for the empty-word branches. Track the free tuple through the substitutions and distinguish a simple path from a simple cycle after contraction.

## Sources

Derived here from the path and expansion definitions. See Diego Figueira and Miguel Romero, *Conjunctive Regular Path Queries under Injective Semantics*, arXiv:2304.06232v1, §2, Proposition 2.3.
