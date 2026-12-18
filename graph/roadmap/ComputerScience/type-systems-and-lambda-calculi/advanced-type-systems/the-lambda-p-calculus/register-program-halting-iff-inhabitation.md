# A register program halts exactly when its initial state type is inhabited

For every register program $P$ with conditional decrement and every initial vector $\vec a\in\mathbb N^m$ for its $m$ registers, execution from position $1$ reaches halt if and only if there exists a term $M$ of the pure type system λP such that

$$
\Gamma_P\vdash M:P_1\,\bar{\vec a}.
$$

Here $\Gamma_P$ is the context of the program and $\bar{\vec a}$ supplies the numerals for the initial contents in register order. The term $M$ need not be in normal form.

## Depends on

- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [The λP context of a register program](register-program-context-in-lambda-p.md)
- [The calculus λP](the-calculus-lambda-p.md)
- [Typing in a pure type system](../../calculus-of-constructions/typing-2.md)

## Proof depends on

- [Normal inhabitants of register state types](normal-inhabitants-of-register-state-types.md)
- [Pure type systems and the calculus of constructions](../pure-type-systems-and-the-calculus-of.md), for strong normalization and subject reduction in the λ-cube.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 760, Theorem 4 (equivalence), its reverse implication and the following Claim (normalization, subject reduction and the shape of a normal inhabitant); pp. 758–759, Definitions 1 and 2 (inputs and encoding).
