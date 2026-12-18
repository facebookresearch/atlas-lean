# Boolean evaluation with uninitialized variables

For a state $s$ mapping variable names to integers where initialized, define
$B_s(b)$ on Boolean expressions $b$ to return a truth value or fail.
A truth constant returns itself. Negation complements the result of its operand.
Conjunction takes the conjunction of both results. A comparison $a_1 < a_2$
tests whether the arithmetic value $E_s(a_1)$ is strictly less than $E_s(a_2)$.
Each operation fails if any operand fails, even a conjunction whose first
operand evaluates to false.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Arithmetic evaluation with uninitialized variables](arithmetic-evaluation-with-uninitialized-variables.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.2, p. 149.
