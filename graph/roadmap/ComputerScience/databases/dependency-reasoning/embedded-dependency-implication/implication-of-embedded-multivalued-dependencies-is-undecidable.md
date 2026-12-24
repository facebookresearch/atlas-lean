# Implication and finite implication of embedded multivalued dependencies are undecidable

Code attributes by natural numbers. For a finite set $\Sigma$ of
[embedded multivalued dependencies](embedded-multivalued-dependency.md) and an embedded multivalued dependency
$\sigma$, let $U$ be the finite set of attributes that occur in $\Sigma$ and $\sigma$, and say that $\Sigma$ implies
(finitely implies) $\sigma$ when it does over $U$. The predicate "$\Sigma$ implies $\sigma$" on such pairs
$(\Sigma, \sigma)$ is not
[decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and
neither is the predicate "$\Sigma$ finitely implies $\sigma$".

## Depends on

- [Embedded multivalued dependency](embedded-multivalued-dependency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Implication of embedded multivalued dependencies from premises with functional dependencies is undecidable](implication-of-emvds-with-functional-dependency-premises-is-undecidable.md)
- [Eliminating functional dependencies from an implication of an embedded multivalued dependency](eliminating-functional-dependencies-from-emvd-implications.md)

## Sources

- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, Theorem 2 (p. 1847), proved on pp. 1848–1851 from Theorem 1 (p. 1847, implications whose premises mix functional dependencies and embedded multivalued dependencies) by eliminating the functional dependencies (Theorems 3 and 4). The corrigendum explains (p. 1847) that the 1995 paper's step from Theorem 1 to embedded multivalued dependencies alone was not proved there, and supplies that step.
- C. Herrmann, *On the undecidability of implications between embedded multivalued database dependencies*, Inform. and Comput. 122 (1995) 221–235, doi:10.1006/inco.1995.1148 (not read; unverified).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <https://webdam.di.ens.fr/Alice/pdfs/all.pdf>, Theorem 10.1.2(2) (p. 220) and the bibliographic notes to Chapter 10 (p. 234), which credit the extension to embedded multivalued dependencies to a 1992 technical report of Herrmann.
