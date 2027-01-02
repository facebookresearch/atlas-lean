# Tick reachability reduces to dense-time reachability on the same topology

For any topology $T=(P,C,E)$, every system of communicating tick automata on $T$ can be effectively transformed into a system of communicating timed automata on the same $T$ such that one system has a run if and only if the other does. In the dense-time system, each process has finitely many control locations, finitely many local clocks with nonnegative real values, and finitely many transition rules for discrete actions over a finite alphabet. In place of ticks, a delay of any nonnegative real duration adds that duration to every clock without changing locations or queues. Communication and internal actions still occur one process at a time under the same FIFO rules; their transitions may require conjunctions of comparisons between local clocks and nonnegative integers and may reset selected local clocks to zero. There are no location invariants. A run starts at designated initial locations and ends at designated final locations, with every clock zero and every channel empty at both endpoints.

## Depends on

- [Systems of communicating tick automata](communicating-tick-automata.md)
- [Timed Büchi automata and timed regular languages](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/timed-buchi-automata.md)

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Frédéric Herbreteau, Amelie Stainer and Grégoire Sutre, "Reachability of Communicating Timed Processes", FoSSaCS (2013), doi:10.1007/978-3-642-37075-5_6; arXiv:1209.0571v2, Section 4, timed-automaton semantics and the paragraph "From tick automata to timed automata" on p. 14.
