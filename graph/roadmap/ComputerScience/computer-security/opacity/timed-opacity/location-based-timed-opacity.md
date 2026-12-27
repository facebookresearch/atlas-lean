# Location-based opacity for timed automata

Let $A$ be a timed automaton with a finite set of locations $Q$, a designated initial location, finitely many clocks, and a finite action alphabet $\Sigma$ that does not contain the silent label $\tau$. Its finite edge set may use labels in $\Sigma\cup\{\tau\}$. Each edge has a guard that is a conjunction of comparisons of individual clocks with integers, and a set of clocks to reset. A finite run starts in the initial location with every clock zero. It may delay by any nonnegative real amount, increasing every clock by that amount, and may take an edge from its current location when the guard holds, setting the specified clocks to zero. The trace of a run lists its non-silent actions with their elapsed times from the start, in run order; equal consecutive time stamps and the empty trace are allowed. Fix an observable alphabet $\Sigma_o\subseteq\Sigma$. The observation of a run is its trace with all entries outside $\Sigma_o$ deleted, leaving the other time stamps unchanged. A set of locations $H\subseteq Q$ is location-opaque if every observation of a finite run of $A$ is also the observation of some finite run of $A$ whose terminal location lies in $Q\setminus H$.

## Depends on

- [Timed Büchi automata and timed regular languages](../../../../TheoryOfComputation/omega-automata-and-games/timed-automata/timed-buchi-automata.md)

## Proof depends on

None.

## Sources

- Franck Cassez, "The dark side of timed opacity", Advances in Information Security and Assurance (ISA 2009), doi:10.1007/978-3-642-02617-1_3, Sections 2.1–2.2 and Section 4.1, Definition 4.
