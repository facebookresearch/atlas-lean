# Truth of universal-existential Boolean formulas is $\Pi_2^p$-complete

Consider closed quantified Boolean formulas of the form

$$
\forall \bar x\,\exists \bar y\,\psi(\bar x,\bar y),
$$

where $\bar x$ and $\bar y$ are disjoint lists of distinct Boolean variables and $\psi$ is a
quantifier-free Boolean formula over those variables. The input gives both lists and the formula
as an explicit tree, with no sharing of subformulas. An empty list has just one assignment.
A yes instance is one in which every assignment of truth values to $\bar x$ admits an assignment
to $\bar y$ making $\psi$ true. Malformed encodings are rejected.

This decision problem belongs to $\Pi_2^p$, and every decision problem in $\Pi_2^p$ reduces to it
by a polynomial-time many-one reduction.

## Depends on

- [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Evaluation of a Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/eval.md)
- [Bitstring encodings](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [The first level of the polynomial hierarchy is NP, and each level lies in the next universal level](../../../../TheoryOfComputation/complexity-classes/polynomial-hierarchy/sigma-one-is-np-and-alternation-levels.md)
- [The decision problem $\mathrm{QSAT}_k$](../../../../TheoryOfComputation/completeness-other-classes/quantified-boolean-formulas-with-bounded-alterna/qsat-kdec.md)
- [$\mathrm{QSAT}_k$ is $\Sigma_k^p$-complete, uniformly in $k$](../../../../TheoryOfComputation/completeness-other-classes/quantified-boolean-formulas-with-bounded-alterna/qsat-k-sigma-k-complete.md)
- [Transitivity of polynomial-time many-one reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- M. Bun, [*CAS CS 535: Complexity Theory*, Fall 2023, Lecture Notes 13](https://cs-people.bu.edu/mbun/courses/535_F23/lectures/lec13.pdf), §2, opening of the proof of Theorem 3 (the $\Pi_2$-SAT problem).
- M. Krötzsch, S. Mennicke and L. Gerlach, [*Complexity Theory*, Lecture 17: The Polynomial Hierarchy](https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf), 11 December 2023, Theorems 17.8 and 17.9 (slides 15 and 18, universal level $k=2$).
