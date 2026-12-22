# Finite and unrestricted implication of embedded multivalued dependencies differ

Code attributes by natural numbers. For a finite set $\Sigma$ of
[embedded multivalued dependencies](embedded-multivalued-dependency.md) and an embedded multivalued dependency
$\sigma$, let $U$ be the finite set of attributes that occur in $\Sigma$ and $\sigma$, and say that $\Sigma$ implies
(finitely implies) $\sigma$ when it does over $U$. Then:

- the predicate "$\Sigma$ finitely implies $\sigma$" on such pairs $(\Sigma, \sigma)$ is not
  [recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md);
- the predicate "$\Sigma$ implies $\sigma$" on such pairs is not
  [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md);
- there is such a pair in which $\Sigma$ finitely implies $\sigma$ but does not imply it.

## Depends on

- [Embedded multivalued dependency](embedded-multivalued-dependency.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Implication of template and equality-generating dependencies is recognizable and finite implication is co-recognizable](implication-of-template-dependencies-is-recognizable.md)
- [Embedded multivalued dependencies as template dependencies](embedded-multivalued-dependencies-as-template-dependencies.md)
- [Implication and finite implication of embedded multivalued dependencies are undecidable](implication-of-embedded-multivalued-dependencies-is-undecidable.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <https://webdam.di.ens.fr/Alice/pdfs/all.pdf>, Theorem 10.1.2(2) (p. 220): for embedded multivalued dependencies the two implications differ and both are undecidable, finite implication is not recursively enumerable, and unrestricted implication is not co-recursively enumerable.
- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, Theorem 2 (p. 1847).
- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, p. 4 (template dependencies include embedded multivalued dependencies) and pp. 6–7 (if finite implication always gave implication, both problems would be solvable).
