# Tick reachability reduces to communicating counter reachability

Fix a topology $T=(P,C,E)$ in which any two processes are joined by an undirected path. A communicating counter system on $T$ uses the same FIFO communication rules as a system of communicating tick automata, but has no tick actions. Each process instead has finitely many control locations and finitely many private nonnegative integer counters. A local counter operation increments a counter, decrements it only if it is positive, or tests that it is zero without changing it. A run starts and ends with all channels empty and all counters zero, at designated initial and final control locations respectively. For fixed $T$, a system of communicating tick automata on $T$ can be transformed in linear time into a communicating counter system on the same topology with a run exactly when the original system has one. The transformed system has one counter per channel, located at its receiver, and permits zero tests only on the counters associated with channels in $E$.

## Depends on

- [Systems of communicating tick automata](communicating-tick-automata.md)

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Frédéric Herbreteau, Amelie Stainer and Grégoire Sutre, "Reachability of Communicating Timed Processes", FoSSaCS (2013), doi:10.1007/978-3-642-37075-5_6; arXiv:1209.0571v2, Section 3, Proposition 1, and Appendix B.1.
