# Kobayashi: a type system for deadlock-free processes

Channel types carrying usages with time-stamped obligations and capabilities can guarantee more than safety: every pending communication of a well-typed process eventually succeeds.

**Theorem (Kobayashi, 2002).** Let channel types of the pi-calculus be annotated with usages describing the sequence of inputs and outputs allowed on a channel, and let each input and output carry an obligation level and a capability level, ordered so that a capability of level $n$ may be fulfilled only by an obligation of level at most $n$. Define the type system in which parallel composition combines usages, restriction requires the usage of the bound channel to be reliable, and the level discipline forbids circular dependencies between obligations and capabilities. Then every well-typed process is lock free: in every fair reduction sequence, every input or output prefix that becomes enabled is eventually consumed. For the finite (replication-free and recursion-free) fragment the typing constraints are solvable, so types can be inferred automatically.

## Expansion

A formalization needs usages with their composition and reliability predicate, levels with their ordering, the typing rules, and the fairness notion under which lock freedom is stated. Subject reduction is proved first, tracking how usages and levels evolve along reductions.

Lock freedom is then proved by well-founded induction on the capability levels: a pending action of minimal level cannot be blocked forever, because the process it waits for has a strictly smaller obligation level.

Key unstated prerequisites needed before this node is ready for formalization:

- Usages with composition, reliability, and the obligation and capability level annotations.
- Subject reduction for the usage type system, including the evolution of levels.
- The fairness assumption and the well-founded induction on levels establishing lock freedom.

## Depends on

- [Binary session types and type safety](../session-types/binary-session-types-and-type-safety.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Proof depends on

- [Binary session types and type safety](../session-types/binary-session-types-and-type-safety.md)
- [Deadlock freedom of Classical Processes](../session-types/classical-processes/deadlock-freedom-of-classical-processes.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Sources

- N. Kobayashi, A type system for lock-free processes, Information and Computation 177(2) (2002), 122–159, [https://doi.org/10.1006/inco.2002.3171](https://doi.org/10.1006/inco.2002.3171) (main theorems).
