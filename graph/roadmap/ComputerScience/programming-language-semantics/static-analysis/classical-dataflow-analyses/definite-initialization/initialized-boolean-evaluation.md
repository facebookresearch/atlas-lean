# Boolean evaluation succeeds on initialized variables

Let $s$ be a partial integer state and $b$ a Boolean expression of IMP.
If its set of variables $V(b)$ is contained in $\operatorname{dom}(s)$,
then $B_s(b)$ returns a truth value.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Arithmetic evaluation with uninitialized variables](arithmetic-evaluation-with-uninitialized-variables.md)
- [Boolean evaluation with uninitialized variables](boolean-evaluation-with-uninitialized-variables.md)

## Proof depends on

- [Arithmetic evaluation succeeds on initialized variables](initialized-arithmetic-evaluation.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.2, Lemma 10.2, p. 150.
- T. Nipkow and G. Klein, [*Concrete Semantics*](https://concrete-semantics.org/imp.pdf), companion theories, 21 January 2026, §9.2, `bval_Some`, p. 60.
