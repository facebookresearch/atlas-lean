# GPS and PGPS have the same aggregate busy periods

Run fluid GPS and its PGPS scheduler at the same rate $c>0$ on the same packet arrivals, starting with both nodes empty before time $0$. In either node, the aggregate backlog at time $t$ is the total length of packets arriving at or before $t$, minus the bits served by time $t$ across all flows. In PGPS, count bits already transmitted even if their packet is still in transmission. An aggregate busy period is a maximal interval of times on which this backlog is positive. The two nodes have the same aggregate busy periods.

## Depends on

- [Fluid GPS with packet finish times](fluid-gps-packet-finish-times.md)
- [Packet-by-packet generalized processor sharing](packet-by-packet-generalized-processor-sharing.md)

## Proof depends on

None.

## Sources

- J.-Y. Le Boudec and P. Thiran, Network Calculus: A Theory of Deterministic Queuing Systems for the Internet, Lecture Notes in Computer Science 2050, Springer, 2001; online version dated August 23, 2022, https://leboudec.github.io/netcal/latex/netCalBook.pdf, Section 2.1.2, opening paragraph of the proof of Proposition 2.1.1, p. 69.
