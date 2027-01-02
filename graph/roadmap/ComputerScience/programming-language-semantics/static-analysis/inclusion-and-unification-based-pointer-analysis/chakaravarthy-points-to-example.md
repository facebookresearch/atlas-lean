# Chakaravarthy's four-variable points-to example

For distinct variables $a,b,c,d$, consider the assignment set

$$A = \{a := \&c,\quad c := \&b,\quad b := \&a,\quad b := a,\quad {*}b := c,\quad d := {*}a\}.$$

The two parts of the example ask for the following comparison:

1. The least solution of Andersen's inclusion constraints puts $c$ in the points-to set of $d$.
2. In contrast, $c \notin \mathrm{pt}_{\mathrm{exact}}(d)$: no finite sequence drawn from $A$, with arbitrary order and repetition, makes $d$ point to $c$. All four cells start undefined and every read must be initialized.

## Depends on

- [Andersen's inclusion constraints](andersen-s-inclusion-constraints.md)
- [Precise flow-insensitive points-to sets for normalized assignments](precise-points-to-sets.md)

## Proof depends on

- [Safety by inductive invariants](../../../program-logics-and-verification/safety-verification/safety-by-inductive-invariants.md), for the second part.

## Expansion

Check the second part against Chakaravarthy's treatment of flow-insensitive analysis, including the initial state and allowed sequences.

## Sources

- A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/spa.pdf), Aarhus University lecture notes, 15 October 2026, §§11.1–11.2, pp. 154–155 (initialization and constraints), and Exercise 11.5(a)–(b) and its hint, p. 157 (assignments, the two tasks and the simultaneous pointers to rule out).
- The notes attribute the example to V. T. Chakaravarthy, *New Results on the Computability and Complexity of Points-to Analysis*, POPL 2003, pp. 115–125 (not read; unverified).
