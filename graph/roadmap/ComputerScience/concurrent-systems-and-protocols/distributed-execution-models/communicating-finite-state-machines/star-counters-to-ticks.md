# Tick automata on a fixed star simulate counter reachability

Fix a topology $T=(P,C,E)$ with a center $p$ and disjoint sets of leaves $Q$ and $R$, neither containing $p$, such that $P=\{p\}\cup Q\cup R$ and $C=(\{p\}\times Q)\cup(R\times\{p\})$. Either leaf set may be empty. Take a single automaton with finitely many control locations and $|C|$ nonnegative integer counters, with at most $|E|$ counters eligible for zero tests. Its transitions increment one counter, decrement one positive counter, or test an eligible counter for zero without changing it. Its accepting paths start in a designated initial location and end in a designated final location, with all counters zero at both endpoints. For fixed $T$, this automaton can be transformed in linear time into a system of communicating tick automata on $T$ that has a run exactly when the counter automaton has an accepting path.

## Depends on

- [Systems of communicating tick automata](communicating-tick-automata.md)

## Proof depends on

None.

## Sources

- Lorenzo Clemente, Frédéric Herbreteau, Amelie Stainer and Grégoire Sutre, "Reachability of Communicating Timed Processes", FoSSaCS (2013), doi:10.1007/978-3-642-37075-5_6; arXiv:1209.0571v2, Section 3, Theorem 2, and Appendix C.3, Proposition 2.
