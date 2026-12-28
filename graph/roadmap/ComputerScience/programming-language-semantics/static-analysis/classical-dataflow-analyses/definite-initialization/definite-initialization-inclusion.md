# Definite initialization retains its input variables

For every IMP command $c$ and all sets of variable names $A,B$, if the
definite initialization judgment $D(A,c,B)$ holds, then $A\subseteq B$.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Definite initialization of IMP commands](definite-initialization-judgment.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.3, Lemma 10.3, p. 150.
