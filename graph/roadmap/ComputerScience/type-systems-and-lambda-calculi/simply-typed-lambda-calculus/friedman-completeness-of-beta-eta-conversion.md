# Friedman: completeness of beta-eta conversion for the full type hierarchy

The full set-theoretic hierarchy over an infinite set is a complete model of the simply typed lambda calculus: two closed terms are equal in it exactly when they are beta-eta convertible.

**Theorem (Friedman, 1975).** Let $X$ be an infinite set and let the full type hierarchy over $X$ interpret the base type by $X$ and the type $\sigma \to \tau$ by the set of all functions from the interpretation of $\sigma$ to that of $\tau$. For all closed simply typed terms $M$ and $N$ of the same type, $M$ and $N$ have the same denotation in this hierarchy if and only if $M =_{\beta\eta} N$. Soundness is the easy direction; completeness fails for finite $X$, and the hypothesis that $X$ is infinite is therefore necessary.

## Expansion

Completeness is proved by constructing a partial logical relation between the term model and the full hierarchy. One chooses an injection from closed normal forms of base type into $X$ and extends it to higher types by the logical relation clause, showing that the relation is preserved by application and abstraction and that it relates every term to its denotation. If two terms have equal denotations, the relation forces their long normal forms to coincide, which gives $\beta\eta$-convertibility by uniqueness of long normal forms.

A formalization therefore needs long normal forms, their uniqueness up to $\beta\eta$, the definition of a partial logical relation over the hierarchy, and the fundamental lemma for that relation.

Key unstated prerequisites needed before this node is ready for formalization:

- Long (eta-long beta-normal) forms and their uniqueness up to $\beta\eta$-conversion.
- Partial logical relations between the term model and a set-theoretic hierarchy, with the fundamental lemma.
- The use of an infinite base set to separate distinct long normal forms at base type.

## Depends on

- [Simple type assignment à la Curry](decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)

## Proof depends on

- [Statman's theorem on equality of typed terms](decision-problems-for-simple-types/statman-s-theorem-on-typed-equality.md)
- [Simple type assignment à la Curry](decision-problems-for-simple-types/simple-type-assignment-a-la-curry.md)
- [Closed functions evaluate to lambda abstractions](../normalization-of-the-simply-typed-lambda-calculu/closed-function-evaluates-to-lam.md)

## Sources

- H. Friedman, Equality between functionals, in Logic Colloquium (Boston 1972–73), Lecture Notes in Mathematics 453, Springer (1975), 22–37, [https://doi.org/10.1007/bfb0064870](https://doi.org/10.1007/bfb0064870) (main theorem).
