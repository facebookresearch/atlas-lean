# Injective maps from quotients of path expansions

Let $Q$ be a conjunctive regular path query and $G=(V,E)$ a finite graph database over the same finite alphabet. Let $\bar a$ be a tuple of vertices of the arity of $Q$. Then $\bar a$ is an atom-injective answer to $Q$ on $G$ if and only if there exist an atom-injective expansion $F$ of $Q$ and a single injective map from all variables of $F$ into $V$ taking each labelled edge atom to an edge of the same label and the free tuple to $\bar a$.

In the forward direction one can take $F$ to be the quotient of a witnessing ordinary expansion by equality of vertex images. In the reverse direction injectivity on the quotient does not require the original query variables to have distinct images.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansions and atom-injective expansions of a CRPQ](expansions-of-a-crpq.md)
- [Homomorphisms of conjunctive queries](../cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md): use the edge atoms and the distinguished tuple, without constants.
- [Quotient set](../../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Proof depends on

- [Atom-injective answers from path expansions](atom-injective-answers-from-path-expansions.md)
- [Kernel equivalence relation of a function](../../../../../SetTheory/sets-functions-relations/kernel-equivalence-relation-of-a-function.md)

## Expansion

Check Lemma 4.4 and Corollary 4.5 for the permitted identifications. Prove that the quotient map is injective on each nonempty replacement path, not necessarily across paths.

## Sources

Derived here from the path and expansion definitions. See Diego Figueira and Miguel Romero, *Conjunctive Regular Path Queries under Injective Semantics*, arXiv:2304.06232v1, §4.1, Lemma 4.4 and Corollary 4.5.
