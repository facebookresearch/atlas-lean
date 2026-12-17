# Reachability of communicating timed processes over most topologies is undecidable

Finite-state processes with local clocks communicating over unbounded FIFO channels have undecidable reachability unless the communication graph is a polyforest. In discrete time, reachability is decidable exactly for polyforests with at most one channel tested for emptiness per connected component; in dense time, two testable channels in a connected topology already make it undecidable.

**Setting (Clemente, Herbreteau, Stainer and Sutre).** A *topology* $T = \langle P, C, E \rangle$ is a directed graph with a finite set of processes $P$ and channels $C \subseteq P \times P$, together with a set $E \subseteq C$ of channels whose emptiness the receiver can test. It is *weakly connected* if its underlying undirected graph is connected, and a *polyforest* if it is a directed acyclic graph with no undirected cycle. A system of communicating timed processes over $T$ has, for each process, a labeled transition system whose actions are sends $c!m$ on outgoing channels, receives $c?m$ from incoming channels, emptiness tests $c == \varepsilon$ on incoming testable channels, internal actions, and delay actions from a delay domain $D$. Delay actions are performed by all processes simultaneously, all other actions by one process at a time; channel contents are FIFO words over a finite message set. In *communicating tick automata* (discrete time) each process has finitely many states and $D = \{\tau\}$ is a single tick; in *communicating timed automata* (dense time) each process is a timed automaton over its local clocks, with guards comparing clocks to natural numbers, and $D = \mathbb{R}_{\ge 0}$. The *reachability problem* asks whether the system has a run from initial to final local states that starts and ends with all channels empty (Section 2). In the source's semantics the initial and final states of a timed automaton are its initial and final locations with every clock zero, so for communicating timed automata a run must also start and end with every clock zero; in the reduction from tick automata, each process’s tick clock must be zero at acceptance, so no positive delay may follow its last reset or, if never reset, its initialization (Section 4, before Theorem 6).

**Theorem (Clemente, Herbreteau, Stainer and Sutre).**

1. Given a topology $T$, reachability for systems of communicating tick automata over $T$ is decidable if and only if $T$ is a polyforest with at most one testable channel in each weakly connected component; it is undecidable for every other topology.
2. Given a weakly connected topology $T$ with two testable channels, reachability for systems of communicating timed automata over $T$ is undecidable.

For dense time without emptiness tests, the same paper shows reachability decidable exactly on polyforests. Undecidability on non-polyforest topologies holds already without time, for communicating finite-state machines.

## Depends on


- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Timed Büchi automata and timed regular languages](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/timed-buchi-automata.md)
- [Systems of communicating tick automata](communicating-tick-automata.md)

## Proof depends on


- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Tick reachability reduces to communicating counter reachability](ticks-to-communicating-counters.md)
- [Tick automata on a fixed star simulate counter reachability](star-counters-to-ticks.md)
- [Tick reachability reduces to dense-time reachability on the same topology](ticks-to-dense-time.md)

## Expansion

The tick-to-counter reduction broadcasts a fresh tick marker and uses a counter at each receiver to track tick synchronization along each incoming channel. A receiver checks the corresponding counter for zero before testing channel emptiness. The reverse reduction on stars uses one FIFO channel per counter. For the two-testable-channel lower bound on polyforests, the remaining step is to extend the star simulation along the undirected path between the chosen channels in the same weakly connected component, thereby reducing two-counter reachability. On non-polyforest topologies, the untimed lower bound below applies to tick automata by using neither ticks nor emptiness tests. The dense-time reduction transfers both lower bounds without changing topology: each tick accounts for one unit of elapsed time, and the requirement that all clocks end at zero enforces equal tick counts. Together these two cases cover every weakly connected topology with at least two testable channels.

For the decidable direction, the remaining reduction first uses eager communication on each polytree to turn the communicating counter system into a product without FIFO channels (Theorem 1). It then composes the component machines sequentially, records their tick counts in separate counters and checks equality by decrementing them together at the end, and reuses one zero-tested counter across components, checking that it is zero at each handoff. The resulting reachability problem is decidable by the one-zero-tested-counter result of Reinhardt and Bonnet cited in Theorem 3. The non-polyforest lower bound still requires untimed FIFO reachability undecidability on every non-polyforest topology, with neither ticks nor emptiness tests, as cited there to Pachl and to La Torre, Madhusudan and Parlato.

## Sources

- Lorenzo Clemente, Frédéric Herbreteau, Amelie Stainer and Grégoire Sutre, "Reachability of Communicating Timed Processes", Foundations of Software Science and Computation Structures (FoSSaCS 2013), Lecture Notes in Computer Science, pp. 81–96, 2013, <https://doi.org/10.1007/978-3-642-37075-5_6>; Definitions 1 and 2, the definition of polyforests, the semantics of timed automata and the paragraph "From tick automata to timed automata" in Section 4, Theorem 3 (clause 1 above), Theorem 5 and Theorem 6 (clause 2 above) of arXiv:1209.0571v2, read at <https://arxiv.org/abs/1209.0571v2>.
