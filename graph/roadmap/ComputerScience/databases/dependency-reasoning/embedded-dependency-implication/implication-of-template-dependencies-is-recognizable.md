# Implication of template and equality-generating dependencies is recognizable and finite implication is co-recognizable

Fix whether universes are typed or untyped, and code attributes and the values of their domains by natural numbers, so
that a triple $(U, \Sigma, \sigma)$ of a finite universe $U$, a finite set $\Sigma$ of
[template and equality-generating dependencies](template-dependency.md) over $U$ and one such dependency $\sigma$ over
$U$ is coded by a natural number. The predicate "$\Sigma \models \sigma$" on such triples is
[recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md),
and the predicate "$\Sigma \models_f \sigma$" is
[co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md).

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Informally uses

- [Soundness and completeness of first-order natural deduction](../../../../Logic/first-order-logic/g-del-s-completeness-theorem/provable-iff-models.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Section 2.3 (pp. 6–7: since dependencies are first-order sentences, the set of pairs $(\Sigma, \sigma)$ with $\Sigma \models \sigma$ and the set of pairs with $\Sigma \not\models_f \sigma$ are recursively enumerable) and p. 16 (the second set again, for typed template dependencies).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Section 10.1, p. 219 (unrestricted implication of dependencies is recursively enumerable and finite implication is co-recursively enumerable, as for all first-order sentences).
