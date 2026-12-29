# Implication of typed template and equality-generating dependencies is undecidable

There are a typed universe $U$ and a typed equality-generating dependency $\sigma$ over $U$ with the following
property, where each attribute $A \in U$ takes as value set the tagged copy $\mathbb{N} \times \{A\}$, so that a finite
set of typed [template and equality-generating dependencies](template-dependency.md) over $U$ is a finite object coded
by a natural number. The predicate "$\Sigma \models \sigma$" on finite sets $\Sigma$ of typed template and
equality-generating dependencies over $U$ is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and neither is the predicate
"$\Sigma \models_f \sigma$".

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Theorem 2(1) (p. 16), proved on pp. 7–16 from the untyped result stated as Theorem 1 (p. 7, credited to Beeri and Vardi) through the translation of untyped tuples and relations into typed ones (Sections 3 and 4), which uses a typed universe of six attributes (p. 7).
