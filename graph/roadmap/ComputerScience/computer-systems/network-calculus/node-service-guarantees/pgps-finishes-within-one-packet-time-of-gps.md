# PGPS finishes within one packet time of GPS

In a [PGPS](packet-by-packet-generalized-processor-sharing.md) node of total rate $c$ whose packets have size at most $L$, every packet finishes transmission no later than its GPS finish time plus $L/c$.

## Depends on


- [Packet-by-packet generalized processor sharing](packet-by-packet-generalized-processor-sharing.md)
- [Fluid GPS with packet finish times](fluid-gps-packet-finish-times.md)

## Proof depends on

- [GPS and PGPS have the same aggregate busy periods](gps-pgps-share-busy-periods.md)
- [Packets after the last GPS finish-time inversion arrive after it starts](pgps-arrivals-after-last-inversion.md)
- [GPS service budget for the final packets of a PGPS busy-period segment](pgps-suffix-gps-service-budget.md)

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Section 2.1.2, Proposition 2.1.1.
- A. K. Parekh and R. G. Gallager, "A generalized processor sharing approach to flow control in integrated services networks: the single-node case", *IEEE/ACM Transactions on Networking* 1(3):344–357, 1993, the result quoted there.
