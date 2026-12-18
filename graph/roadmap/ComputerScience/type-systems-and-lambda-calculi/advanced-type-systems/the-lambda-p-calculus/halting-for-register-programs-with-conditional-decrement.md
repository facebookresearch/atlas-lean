# Halting is undecidable for register programs with conditional decrement

No algorithm decides, given a register program $P$ with conditional decrement and an initial vector $\vec a \in \mathbb N^m$ for its $m$ registers, whether execution from instruction $1$ reaches the halt instruction. The register count and the length of the program are not fixed.

## Depends on

- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof needs the simulation of partial recursive functions by programs with this exact instruction set, including divergence on inputs where the function is undefined. The increment and the zero case of the test must both fall through to the next position.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 758, opening paragraph (computational power and undecidability of halting) and Definition 1 (instruction set and inputs).
