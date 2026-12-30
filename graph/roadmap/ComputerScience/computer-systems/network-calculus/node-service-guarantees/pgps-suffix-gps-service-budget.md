# GPS service budget for the final packets of a PGPS busy-period segment

Run PGPS at rate $c>0$, using the fluid GPS finish times for the same arrivals and rate. Packets arriving at a selection instant are available for that selection. Fix a PGPS departure and number the packets departing up to and including it as $1,\dots,n$ in PGPS departure order. Let $b$ be the first packet index in the aggregate busy period in which packet $n$ starts transmission, and let $t_0$ be the start of that period. For $1\le j\le n$, write $\theta_j$ for packet $j$'s GPS finish time and $\ell_j$ for its length in bits. If there is an index $m$ with $b\le m<n$ and $\theta_m>\theta_n$, take $m_0$ to be the largest such index and $s$ to be the PGPS transmission start time of packet $m_0$. Otherwise set $m_0=b-1$ and $s=t_0$. Then

$$\sum_{j=m_0+1}^{n}\ell_j\le c(\theta_n-s).$$

## Depends on

- [Fluid GPS with packet finish times](fluid-gps-packet-finish-times.md)
- [Packet-by-packet generalized processor sharing](packet-by-packet-generalized-processor-sharing.md)
- [GPS and PGPS have the same aggregate busy periods](gps-pgps-share-busy-periods.md)

## Proof depends on

- [Packets after the last GPS finish-time inversion arrive after it starts](pgps-arrivals-after-last-inversion.md)

## Sources

- J.-Y. Le Boudec and P. Thiran, Network Calculus: A Theory of Deterministic Queuing Systems for the Internet, Lecture Notes in Computer Science 2050, Springer, 2001; online version dated August 23, 2022, https://leboudec.github.io/netcal/latex/netCalBook.pdf, Section 2.1.2, proof of Proposition 2.1.1, p. 69 (the GPS service inequalities in both cases).
