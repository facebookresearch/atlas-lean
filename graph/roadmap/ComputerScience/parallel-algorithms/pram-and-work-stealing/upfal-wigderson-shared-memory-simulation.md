# Upfal–Wigderson: simulating shared memory on a bounded-degree network

Upfal and Wigderson showed that a bounded-degree network of $n$ processors can deterministically simulate each step of an $n$-processor PRAM with polynomially many shared variables in $O(\log n (\log\log n)^2)$ time, by storing several copies of each variable and accessing a majority of them.

**Theorem (Upfal and Wigderson, 1987).** For every constant $k \ge 1$ and all sufficiently large $n$ there are a network of bounded degree with $n$ processors and $n$ memory modules, an odd number $2c - 1$ of copies per variable with $c$ depending only on $n$ and $k$, and a fixed assignment (memory map) of the $2c - 1$ copies of each of $m = \lceil n^k \rceil$ shared variables to modules, with the following property. Every step of an $n$-processor EREW PRAM with $m$ shared variables, in which each processor reads or writes at most one variable, can be simulated deterministically by the network in $O\bigl(\log n\, (\log\log n)^2\bigr)$ time. Each read or write accesses some $c$ of the $2c - 1$ copies (a majority) of its variable; each copy stores a timestamp, a write updates the copies it accesses with the current time, and a read returns the value of the accessed copy with the latest timestamp, which is the most recently written value. The memory map is shown to exist by a probabilistic expansion argument and is fixed in advance, independently of the program being simulated.

## Expansion

Because any two majorities of the $2c - 1$ copies intersect, the accessed majority of a read contains at least one copy written by the most recent write, and that copy carries the latest timestamp, so reads are correct. The memory map is a bipartite graph between variables and modules with strong expansion: every set of at most $n$ variables has copies spread over many modules, so in each phase a constant fraction of the pending requests can be served with low congestion at the modules. Requests are routed on an expander-based network, and repeating phases with geometrically fewer unresolved requests yields the stated time per simulated step.

Key unstated prerequisites needed before this node is ready for formalization:

- The EREW PRAM model and simulation of its steps on bounded-degree networks.
- Expander graphs and the expansion property of the bipartite memory map between variables and modules.
- Majority (quorum) replication with timestamps and the intersection of any two majorities.
- Routing on bounded-degree networks and the phase analysis yielding $O(\log n (\log\log n)^2)$ time per step.

## Depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)

## Proof depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)
- [Uniform vertex expander](../../../GraphTheory/graph-families-and-operations/expansion-and-mixing/expander-graphs/is-uniform-vertex-expander.md)

## Sources

- E. Upfal and A. Wigderson, “How to share memory in a distributed system”, *Journal of the ACM* 34(1) (1987), 116–127, [doi:10.1145/7531.7926](https://doi.org/10.1145/7531.7926) (main theorem: deterministic simulation of PRAM steps on a bounded-degree network in $O(\log n(\log\log n)^2)$ time with majority access to replicated variables).
