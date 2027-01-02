# Two-counter machines are simulated almost surely by stochastic hybrid systems

A *two-counter machine* has finitely many control states, one of them a halting state, and in each other state one of the two instructions: add $1$ to a counter and go to a
given state; or, if a given counter is $0$, go to a given state, and otherwise subtract $1$ from it and go to a given state. It starts in an initial state with both counters $0$. This is the model of [two-register Minsky programs](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md), and $M$ *halts* if a run from the initial configuration reaches the halting state.

From a two-counter machine $M$ one can compute a [linear stochastic hybrid system with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md) with
five variables, in which all slopes are $1$ or $2$, a state $s$ of it with rational coordinates, and a location $h$, such that

$$
\Pr_s(\mathsf{F} \{h\}) = \begin{cases} 1 & \text{if } M \text{ halts,} \\ 0 & \text{if } M \text{ does not halt.} \end{cases}
$$

## Expansion

A good expansion adds a page for the encoding: a counter is stored as the difference of two variables, up to an error whose bound is itself stored as such a difference and is
at least halved in each step of the machine.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- The result is derived here.
