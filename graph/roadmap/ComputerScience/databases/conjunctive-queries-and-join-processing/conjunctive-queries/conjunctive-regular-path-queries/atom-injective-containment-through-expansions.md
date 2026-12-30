# Atom-injective containment through atom-injective expansions

Let $Q_1$ and $Q_2$ be [conjunctive regular path queries](crpqs-under-injective-semantics.md) over the same finite alphabet, with free-variable tuples of the same length. Then $Q_1 \subseteq_{a\text{-}inj} Q_2$ if and only if, for every [atom-injective expansion](expansions-of-a-crpq.md) $F$ of $Q_1$, there are an expansion $E$ of $Q_2$ and a map $h$ from the variables of $E$ to those of $F$ such that

- $h$ sends every atom $u \xrightarrow{a} v$ of $E$ to an atom $h(u) \xrightarrow{a} h(v)$ of $F$,
- $h$ sends the free tuple of $E$ to that of $F$, and
- $h$ is injective on the variables of each atom of $Q_2$ whose word in $E$ is nonempty.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Expansions and atom-injective expansions of a CRPQ](expansions-of-a-crpq.md)

## Proof depends on

None.

## Expansion

A good expansion checks the statement against Proposition 4.6 of the source and adds pages for the results its proof uses:

- the atom-injective evaluation of a CRPQ through the homomorphisms from its expansions that are injective on each atom (Proposition 2.3 of the source);
- the atom-injective evaluation of a CRPQ through the injective homomorphisms from its atom-injective expansions (Lemma 4.4 and Corollary 4.5 of the source).

## Sources

- Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective Semantics", in *Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2023)*, ACM, 2023, pp. 231–240, <https://doi.org/10.1145/3584372.3588664>; arXiv:2304.06232v1, Proposition 4.6 (Section 4.1), equivalence of items (1) and (2), with the proof in Appendix B (not read; unverified).
