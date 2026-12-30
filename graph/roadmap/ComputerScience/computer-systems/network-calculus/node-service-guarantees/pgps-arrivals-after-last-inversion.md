# Packets after the last GPS finish-time inversion arrive after it starts

Run PGPS at rate $c>0$, using the fluid GPS finish times for the same arrivals and rate. Packets arriving at a selection instant are available for that selection. Fix a PGPS departure and number the packets departing up to and including it as $1,\dots,n$ in PGPS departure order. Let $b$ be the index of the first packet transmitted in the aggregate busy period in which packet $n$ starts transmission, and let $\theta_j$ be the GPS finish time of packet $j$. If some index $m$ with $b\le m<n$ satisfies $\theta_m>\theta_n$, let $m_0$ be the largest such index and let $s$ be the PGPS transmission start time of packet $m_0$. Then every packet $j$ with $m_0<j\le n$ arrives strictly after $s$.

## Depends on

- [Fluid GPS with packet finish times](fluid-gps-packet-finish-times.md)
- [Packet-by-packet generalized processor sharing](packet-by-packet-generalized-processor-sharing.md)
- [GPS and PGPS have the same aggregate busy periods](gps-pgps-share-busy-periods.md)

## Proof depends on

None.

## Sources

- J.-Y. Le Boudec and P. Thiran, Network Calculus: A Theory of Deterministic Queuing Systems for the Internet, Lecture Notes in Computer Science 2050, Springer, 2001; online version dated August 23, 2022, https://leboudec.github.io/netcal/latex/netCalBook.pdf, Section 2.1.2, proof of Proposition 2.1.1, p. 69 (selection of the last earlier departure with a later GPS finish time).
