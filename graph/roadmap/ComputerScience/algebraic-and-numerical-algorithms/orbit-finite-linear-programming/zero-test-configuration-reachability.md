# Configuration reachability with simultaneous updates and zero tests is undecidable

No algorithm decides the following problem. Given a natural number $d$, a finite set $I$ of simultaneous instructions on $d$ counters with zero tests, and configurations $c_0,c_f\in\mathbb N^d$, is there a run from $c_0$ to $c_f$? Both endpoints are specified in full. The dimension is part of the input, not fixed in advance.

For definiteness this page encodes the input as a bracketed, comma-separated list $[d,I,c_0,c_f]$. The set $I$ is a list without repetitions, and each instruction and each configuration is a list of length $d$ in counter order. Use binary numerals without leading zeros except for $0$, a minus sign for negative updates and the separate token `Z` for a zero test. Malformed strings count as negative instances. Empty lists are allowed where the lengths permit them, and reachability includes runs of length zero.

## Depends on

- [Counter machines with simultaneous updates and zero tests](simultaneous-counter-instructions.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Reachability from a fixed configuration of a fixed Minsky program is undecidable](../../../TheoryOfComputation/equivalence-of-models/counter-machines/fixed-minsky-configuration-reachability-is-undecidable.md)

## Expansion

Give the configuration correspondence for the simulation in footnote 9, with one additional counter per control state. For the two-register program it must preserve and reflect reachability of the specified target triple, including transitions back to the same label. The footnote sketches the simulation but does not spell out this correspondence.

## Sources

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §9, p. 28, paragraph after (41) and footnote 9 (reachability, undecidability and simulation by additional counters).
- F. Wolter and M. Zakharyaschev, [*Undecidability of the unification and admissibility problems for modal and description logics*](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), authors' March 2007 manuscript, §2, pp. 4–5, after Theorem 2.3 (the particular Minsky reachability prerequisite, not the simulation).
- F. Wolter and M. Zakharyaschev, [*Undecidability of the unification and admissibility problems for modal and description logics*](https://doi.org/10.1145/1380572.1380574), *ACM Transactions on Computational Logic* 9(4), article 25, 2008 (not read; unverified).
