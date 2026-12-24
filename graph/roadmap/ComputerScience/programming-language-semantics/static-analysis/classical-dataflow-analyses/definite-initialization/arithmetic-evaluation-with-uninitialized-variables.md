# Arithmetic evaluation with uninitialized variables

A state $s$ is a partial function from variable names to integers. Its domain
$\operatorname{dom}(s)$ is the set of initialized variables. Write $s[x\mapsto n]$
for the state that gives the variable $x$ the integer $n$ and agrees with $s$
everywhere else.

For an arithmetic expression $a$, define $E_s(a)$ to return an integer or fail.
An integer literal returns its value. A variable $x$ returns $s(x)$ when
$x\in\operatorname{dom}(s)$ and fails otherwise. A sum returns the sum of the
two integer results if both operands succeed, and fails in every other case.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.2, p. 149.
