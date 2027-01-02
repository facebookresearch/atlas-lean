# Free-choice nets with the siphon–trap property are live

Let $N$ be a [free-choice net](../../subclasses-of-petri-nets.md) with at least one place and at least one transition, and let $M_0$ be an initial marking of $N$. No connectedness is assumed. If every [siphon](../../siphons-and-traps.md) of $N$ contains a trap marked at $M_0$, then $(N, M_0)$ is [live](../../liveness-and-deadlock-freedom.md).

## Depends on

- [Place/transition Petri nets](../../place-transition-petri-nets.md)
- [State machines, marked graphs and free-choice nets](../../subclasses-of-petri-nets.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)

## Proof depends on

- [Reaching a marking where each transition is live or dead](live-or-dead-marking.md)
- [Marked traps stay marked](../../invariants-siphons-and-traps/marked-traps-stay-marked.md)

## Expansion

The theorem is proved in Hack's master's thesis (§4.1.1, Lemmas 1 and 2 and Theorem 1, pp. 43–49). Marked-trap persistence gives the final contradiction only once a nonempty siphon unmarked at a reachable marking has been found, and that step has no page yet. For a marking where each transition is live or dead and at least one is dead, it needs:

- that no input place of a dead transition loses tokens afterwards;
- that each dead transition has an input place that is unmarked there and into which no live transition puts tokens;
- that one such input place for each dead transition forms a nonempty siphon unmarked there.

A good expansion reads a source that is reachable without any check and that states and proves the theorem with these steps, adds pages for them, links them here and credits that source with exact locators.

## Sources

- M. H. T. Hack, *Analysis of Production Schemata by Petri Nets*, master's thesis, Department of Electrical Engineering, Massachusetts Institute of Technology, February 1972, reproduced as Project MAC report MAC TR-94: §3.1, pp. 39–40 (nets with nonempty sets of places and transitions, firing, live transitions and markings), §3.2, p. 42 (free-choice nets), §3.3, p. 42 (traps, and deadlocks, which are siphons), and §4.1.1, Lemmas 1 and 2 with their proofs and Theorem 1, pp. 43–49.
