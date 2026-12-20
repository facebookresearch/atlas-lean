# Arithmetic evaluation succeeds on initialized variables

Let $s$ be a partial integer state and $a$ an arithmetic expression of IMP.
If its set of variables $V(a)$ is contained in $\operatorname{dom}(s)$,
then there is an integer $n$ such that $E_s(a)=n$.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Arithmetic evaluation with uninitialized variables](arithmetic-evaluation-with-uninitialized-variables.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.2, Lemma 10.1, p. 150.
