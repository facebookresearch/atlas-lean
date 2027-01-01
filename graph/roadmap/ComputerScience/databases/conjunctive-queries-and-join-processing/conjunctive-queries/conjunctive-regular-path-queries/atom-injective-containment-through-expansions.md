# Atom-injective containment through atom-injective expansions

Let $Q_1$ and $Q_2$ be [conjunctive regular path queries](crpqs-under-injective-semantics.md) over the same finite alphabet, with free-variable tuples of the same length. Then $Q_1 \subseteq_{a\text{-}inj} Q_2$ if and only if, for every [atom-injective expansion](expansions-of-a-crpq.md) $F$ of $Q_1$, there are an expansion $E$ of $Q_2$ and a map $h$ from the variables of $E$ to those of $F$ such that

- $h$ sends every atom $u \xrightarrow{a} v$ of $E$ to an atom $h(u) \xrightarrow{a} h(v)$ of $F$,
- $h$ sends the free tuple of $E$ to that of $F$, and
- $h$ is injective on the variables of each atom of $Q_2$ whose word in $E$ is nonempty.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansions and atom-injective expansions of a CRPQ](expansions-of-a-crpq.md)
- [Homomorphisms of conjunctive queries](../cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md): use the edge atoms and the distinguished tuple, without constants.

## Proof depends on

- [Atom-injective answers from path expansions](atom-injective-answers-from-path-expansions.md)
- [Injective maps from quotients of path expansions](injective-maps-from-quotients-of-path-expansions.md)

## Expansion

Check the treatment of empty words and repeated endpoints against Proposition 4.6, items (1) and (2), and Appendix B. In the forward direction use the graph of $F$ with all its variables as vertices, including those occurring only in its free tuple. For the converse compose with the injective map witnessing the left-hand answer.

## Sources

- Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective Semantics", in *Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2023)*, ACM, 2023, pp. 231–240, <https://doi.org/10.1145/3584372.3588664>; arXiv:2304.06232v1, Proposition 4.6 (Section 4.1), equivalence of items (1) and (2), with the proof in Appendix B (not read; unverified).
