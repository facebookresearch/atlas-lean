# Undecidability of reachability for simultaneous zero-test instructions

An instance consists of a dimension $d\in\mathbb N$, a finite set $I$ of [simultaneous counter instructions](simultaneous-counter-instructions.md) and two fully specified configurations $c_0,c_f\in\mathbb N^d$. There is no separate control state. The dimension is part of the input.

Encode the instance as the list $[d,I,c_0,c_f]$. Use brackets and commas for all lists, with no spaces. Write $I$ as a list of distinct instructions in any order. Each instruction and configuration is a list of length $d$ in counter order. Use binary numerals without leading zeros except for `0` itself. Only a negative integer update has a minus sign, before its magnitude. In an instruction, `Z` tests for zero, whereas `0` adds zero without a test.

A string is accepted exactly when it is well formed and some finite run takes $c_0$ to $c_f$. A run may have zero steps. Thus an empty instruction list allows only equal endpoints. Empty vectors are permitted when $d=0$, in which case both configurations are the empty vector. Malformed strings are rejected.

**Theorem.** This language is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Counter machines with simultaneous updates and zero tests](simultaneous-counter-instructions.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../TheoryOfComputation/equivalence-of-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)
- [One-hot control in simultaneous counter instructions](one-hot-control-in-simultaneous-counter-instructions.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Specify a total computable map from the fixed-program problem to these strings. The correspondence must preserve and reflect reachability of the full target triple, including both register values.

## Sources

The formulation with this specific string encoding is derived here.

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §9, p. 28, paragraph after (41) and footnote 9 (reachability, undecidability and simulation by additional counters) (not read; unverified).
- F. Wolter and M. Zakharyaschev, [*Undecidability of the unification and admissibility problems for modal and description logics*](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), authors' March 2007 manuscript, §2, pp. 4–5, after Theorem 2.3 (the particular Minsky reachability prerequisite, not the simulation) (not read; unverified).
- F. Wolter and M. Zakharyaschev, [*Undecidability of the unification and admissibility problems for modal and description logics*](https://doi.org/10.1145/1380572.1380574), *ACM Transactions on Computational Logic* 9(4), article 25, 2008 (not read; unverified).
