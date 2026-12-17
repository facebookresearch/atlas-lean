# Fluid GPS with packet finish times

Fix a rate $c>0$ and a finite nonempty set of flows, each with a positive weight $\phi_i$. The node is empty before time $0$. Each packet arrives in full at a nonnegative time and has a positive length in bits; only finitely many packets arrive by any finite time. Within each flow, packets are ordered by arrival, with a fixed order for simultaneous arrivals. Let $A_i(t)$ be the total length of flow $i$'s packets arriving at or before $t$. In fluid generalized processor sharing (GPS), let $S_i(t)$ be the cumulative bits served from flow $i$. Service is divisible and follows the packet order within each flow. The functions $S_i$ are absolutely continuous on bounded time intervals, with $S_i(0)=0$ and $0\le S_i(t)\le A_i(t)$. For almost every $t\ge 0$, writing $B(t)=\{j:A_j(t)>S_j(t)\}$, the service rate of flow $i$ is $c\phi_i/\sum_{j\in B(t)}\phi_j$ if $i\in B(t)$ and zero otherwise. The GPS finish time of a packet is the first time $S_i$ reaches the sum of the lengths of that packet and all packets preceding it in its flow.

## Depends on

None.

## Proof depends on

None.

## Sources

- J.-Y. Le Boudec and P. Thiran, Network Calculus: A Theory of Deterministic Queuing Systems for the Internet, Lecture Notes in Computer Science 2050, Springer, 2001; online version dated August 23, 2022, https://leboudec.github.io/netcal/latex/netCalBook.pdf, Section 2.1.2, pp. 68–69 (GPS rate rule and Figure 2.1).
