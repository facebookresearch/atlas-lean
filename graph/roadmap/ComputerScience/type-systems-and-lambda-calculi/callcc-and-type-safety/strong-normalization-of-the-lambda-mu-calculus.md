# Parigot: the lambda-mu calculus and classical normalization

Classical proofs compute: the lambda-mu calculus assigns confluent reduction to classical natural deduction, and in the simply typed case every reduction terminates.

**Theorem (Parigot, 1992).** Let the lambda-mu calculus extend the lambda calculus with named terms $[\alpha]M$ and the binder $\mu \alpha. M$, with the structural reduction rules $(\mu \alpha. M)N \to \mu \alpha. M[[\alpha](\cdot N)]$ and the renaming rule, and let its typing rules be the term assignment for classical natural deduction with multiple conclusions. Then reduction is confluent on all terms, and every simply typed lambda-mu term is strongly normalizing: there is no infinite reduction sequence starting from a typable term. Consequently the classical disjunction and negation rules have computational content with unique normal forms, and the typing of the control operator for Peirce's law is derivable.

## Expansion

Confluence is proved by a parallel-reduction argument extended to the structural rules, which must account for substitution of contexts into named subterms. Strong normalization is proved by reducibility candidates: one interprets each type by a set of strongly normalizing terms closed under the structural rules, and shows that every typable term lies in the interpretation of its type, with the $\mu$ case using a saturation property of the candidate under context substitution.

A formalization therefore needs the syntax with two sorts of variables, the structural substitution operation, and the candidate construction.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax of lambda-mu with term and continuation variables, and the structural substitution operation.
- Parallel reduction for the structural rules together with its diamond property.
- Reducibility candidates closed under structural substitution, and the interpretation of classical types.

## Depends on

- [Callcc has the type of Peirce's law](peirce.md)

## Proof depends on

- [Callcc has the type of Peirce's law](peirce.md)
- [Type safety of exceptions and continuations, and Griffin's correspondence](../type-soundness/type-safety-of-exceptions-and-continuations-and.md)
- [Closed functions evaluate to lambda abstractions](../normalization-of-the-simply-typed-lambda-calculu/closed-function-evaluates-to-lam.md)

## Sources

- M. Parigot, Lambda-mu-calculus: an algorithmic interpretation of classical natural deduction, Logic Programming and Automated Reasoning (LPAR 1992), Lecture Notes in Computer Science 624, Springer, 190–201, [https://doi.org/10.1007/bfb0013061](https://doi.org/10.1007/bfb0013061) (main theorems).
