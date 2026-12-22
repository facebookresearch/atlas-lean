# Implication of embedded multivalued dependencies from premises with functional dependencies is undecidable

Code attributes by natural numbers. Consider pairs $(H, F)$ of a finite set $H$ of
[functional dependencies](../../functional-dependencies/fd.md) and
[embedded multivalued dependencies](embedded-multivalued-dependency.md) and one embedded multivalued dependency $F$,
let $U$ be the finite set of attributes that occur in them, and say that $H$ implies (finitely implies) $F$ when
every relation (every finite relation) over $U$ in which every functional dependency of $H$
[holds](../../functional-dependencies/holds-in.md) and every embedded multivalued dependency of $H$ is satisfied also
satisfies $F$. The predicate "$H$ implies $F$" on such pairs is
not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is the predicate "$H$ finitely implies $F$".

## Depends on

- [Functional dependency](../../functional-dependencies/fd.md)
- [A functional dependency holds in a relation](../../functional-dependencies/holds-in.md)
- [Embedded multivalued dependency](embedded-multivalued-dependency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, Theorem 1 (p. 1847), which the corrigendum identifies as what the 1995 paper proved, and the proof of Theorem 2 (p. 1848), where $U$ is the set of attributes of the implication.
- C. Herrmann, *On the undecidability of implications between embedded multivalued database dependencies*, Inform. and Comput. 122 (1995) 221–235, doi:10.1006/inco.1995.1148 (not read; unverified).
