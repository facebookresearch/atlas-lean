# Cali-Gottlob-Lukasiewicz: linear TGDs and Datalog+/- query rewriting

For linear tuple-generating dependencies, whose bodies are single atoms, every conjunctive query can be rewritten into a union of conjunctive queries over the database, so query answering is in AC0 in data complexity and PSPACE-complete in combined complexity.

**Theorem (Calì, Gottlob and Lukasiewicz, 2012).** A *tuple-generating dependency* (TGD) is a sentence $\forall \bar x \forall \bar y\,(\varphi(\bar x, \bar y) \to \exists \bar z\, \psi(\bar x, \bar z))$ with $\varphi$ (the body) and $\psi$ (the head) conjunctions of relational atoms; *Boolean conjunctive query answering* under a finite set $\Sigma$ of TGDs asks, given a finite database $D$ and a Boolean conjunctive query $q$, whether $q$ holds in every model of $D \cup \Sigma$. A TGD is *linear* if its body consists of a single atom; heads may have several atoms, and the arity of the schema is not bounded. For finite sets $\Sigma$ of linear TGDs:

1. for every Boolean conjunctive query $q$ there is a union of conjunctive queries $q_\Sigma$, computable from $q$ and $\Sigma$, each of whose disjuncts has at most as many atoms as $q$, such that $D \cup \Sigma \models q$ if and only if $D \models q_\Sigma$ for every finite database $D$; consequently Boolean conjunctive query answering under fixed $\Sigma$ and $q$ is in $\mathsf{AC}^0$ in data complexity;
2. Boolean conjunctive query answering, with $D$, $\Sigma$ and $q$ all part of the input (arbitrary arity), is $\mathsf{PSPACE}$-complete.

## Expansion

Rewriting proceeds by piece-based backward resolution: a set of query atoms that unifies with the head of a TGD, with existential head variables matched only to variables occurring nowhere else in the query (the piece condition, which accounts for joins through shared nulls), is replaced by the single body atom. Because bodies have one atom, a step never increases the number of atoms, so every rewritten query has at most $\lvert q \rvert$ atoms over at most $\lvert q \rvert \cdot w$ variables, $w$ the maximal arity, plus the constants of $q$; there are finitely many such queries up to renaming, which gives the finite rewriting of item 1 and its correctness against the chase. For the upper bound in item 2, a nondeterministic procedure stores the current rewritten query, of polynomial size, guesses resolution steps one at a time, and accepts when the current query maps into $D$; this uses polynomial space, and Savitch's theorem gives $\mathsf{PSPACE}$. Hardness holds already for inclusion dependencies, which are linear TGDs, by the $\mathsf{PSPACE}$-hardness of their implication problem.

Key unstated prerequisites needed before this node is ready for formalization:

- The chase for TGDs and the bounded derivation-depth property of linear TGDs.
- Termination and correctness of backward query rewriting for linear TGDs.
- $\mathsf{PSPACE}$-hardness of conjunctive query answering under inclusion dependencies.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Implication of inclusion dependencies is PSPACE-complete](../implication-of-inclusion-dependencies-is-pspace-complete.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- A. Calì, G. Gottlob and T. Lukasiewicz, "A general Datalog-based framework for tractable query answering over ontologies", Journal of Web Semantics 14 (2012), pp. 57–83, [doi:10.1016/j.websem.2012.03.001](https://doi.org/10.1016/j.websem.2012.03.001) (results on linear Datalog+/-: first-order rewritability and complexity of query answering).
