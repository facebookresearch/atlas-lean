# Systems of communicating tick automata

A system of communicating tick automata has a topology $T=(P,C,E)$, where $P$ is a finite set of processes, $C\subseteq P\times P$ is the set of directed channels, and $E\subseteq C$ is the set of channels that may be tested for emptiness. Each process has a finite labelled transition system with designated sets of initial and final states. A configuration records one state per process and one finite queue word per channel over a common finite message alphabet. A step labelled by the distinguished tick $\tau$ takes a tick transition in every process and leaves all queues unchanged. Every other step takes a transition in just one process: a send appends a message to an outgoing queue; a receive removes the specified message from the head of an incoming queue if it is there; an emptiness test checks that an incoming channel in $E$ has an empty queue; and an internal action leaves all queues unchanged. A run is a finite path from a configuration with all processes in initial states to one with all processes in final states, with every queue empty at both endpoints. Reachability asks whether such a run exists.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Frédéric Herbreteau, Amelie Stainer and Grégoire Sutre, "Reachability of Communicating Timed Processes", FoSSaCS (2013), doi:10.1007/978-3-642-37075-5_6; arXiv:1209.0571v2, Section 2, Definitions 1 and 2 and the intervening global semantics.
