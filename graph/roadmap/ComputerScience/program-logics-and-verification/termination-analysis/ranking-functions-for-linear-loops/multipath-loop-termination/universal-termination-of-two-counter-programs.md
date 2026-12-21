# Universal termination of two-counter programs is undecidable

Given a deterministic counter program with two counters, no algorithm decides whether it has **no infinite valid execution**. The starting label can be any label of the program, not just its first, and the two starting values range independently over all nonnegative integers. Starting at the halt label permits no step.

The program alone is input. As a coding convention, write the instruction count followed by the instructions in label order. For each instruction write its tag ($0$ for increment, $1$ for decrement, $2$ for test), its counter number ($1$ or $2$) and, for a test only, its positive and zero targets in that order. Represent each natural number $a$ by $1^a0$, concatenate and prefix a $1$ to read the result as a binary numeral. Only codes of well-formed programs are at issue.

## Depends on

- [Valid executions of counter programs with separate tests](valid-counter-program-executions.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The survey states the result without the reduction. An expansion should supply the mortality reduction for two counters, including its treatment of arbitrary starting labels and of decrement at zero. Undecidability from a designated start alone is not the statement needed here.

## Sources

- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, *Termination Analysis of Linear-Constraint Programs*, [survey, arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3), §2.3, pp. 12–13 (universal termination), §2.3.3, p. 17 (model and Theorem 2.4). The coding is local. The survey attributes the theorem to V. D. Blondel, O. Bournez, P. Koiran, C. H. Papadimitriou and J. N. Tsitsiklis, 2001 (not read; unverified).
