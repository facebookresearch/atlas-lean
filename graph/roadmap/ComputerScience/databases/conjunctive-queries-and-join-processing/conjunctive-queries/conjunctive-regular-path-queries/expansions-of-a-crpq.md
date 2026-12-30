# Expansions and atom-injective expansions of a CRPQ

Let $Q(\bar z) = x_1 \xrightarrow{L_1} y_1 \land \cdots \land x_n \xrightarrow{L_n} y_n$ be a [conjunctive regular path query](crpqs-under-injective-semantics.md) over a finite alphabet $\mathbb A$.

Start with an [ordinary expansion](ordinary-expansions-of-a-crpq.md) of $Q$. For each nonempty word use the set of variables on the entire replacement path, counting coincident endpoints only once.

**Atom-injective expansions.** An *atom-injective expansion* of $Q$ is obtained from an expansion by identifying variables along an equivalence relation that never identifies two different variables of the same atom with a nonempty word. Its atoms and its free tuple are the images of those of the expansion.

## Depends on

- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)
- [Ordinary expansions of a CRPQ](ordinary-expansions-of-a-crpq.md)
- [Quotient set](../../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Proof depends on

None.

## Expansion

Check Section 4.1 for the allowed identifications. In particular, distinguish a repeated endpoint already present in the ordinary expansion from a proposed identification of two distinct endpoints on the same path. Check the case of an atom $x \xrightarrow{L} x$.

## Sources

- Diego Figueira and Miguel Romero, "Conjunctive Regular Path Queries under Injective Semantics", in *Proceedings of the 42nd ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2023)*, ACM, 2023, pp. 231–240, <https://doi.org/10.1145/3584372.3588664>; arXiv:2304.06232v1, Section 4.1, for atom-injective expansions (not read; unverified).
