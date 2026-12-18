# Implication and finite implication of typed template dependencies are undecidable

There are a typed universe $U$ and a total typed [template dependency](template-dependency.md) $\sigma$ over $U$ with
the following property. Code finite sets of typed template dependencies over $U$ by natural numbers, through a coding of
the values of the domains. Then the predicate "$\Sigma \models \sigma$" on finite sets $\Sigma$ of typed template
dependencies over $U$ is not
[decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and
neither is the predicate "$\Sigma \models_f \sigma$". In particular, the implication problem and the finite implication
problem for typed template dependencies are undecidable.

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, abstract (p. 3) and Theorem 2(2) (p. 16), proved through Lemma 5 (p. 15) from Theorem 2(1) and the translation of Sections 3 and 4 (pp. 7–16); the translation of Sections 3 and 4 uses a typed universe of six attributes (p. 7).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 10.1.2(2) (p. 220) and the bibliographic notes to Chapter 10 (p. 234), which credit undecidability for typed dependencies to Beeri and Vardi (1981) and to Chandra, Lewis and Makowsky (1981).
