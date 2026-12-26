# Monitorability of safety and co-safety

A prefix can be non-bad without being good. For example, take a finite set of
atoms containing $a$ and let each letter be the set of atoms true at that step.
The safety property $\mathbf{G}\,a$ requires $a$ at every step. It has bad
prefixes but no good ones (K. Havelund and D. Peled, *On monitoring linear temporal properties*,
*Formal Methods in System Design*, published online
2023, [author copy](https://www.havelund.com/Publications/fmsd-clarke-2023.pdf),
§§2.2 and 3, PDF pp. 5 and 7-8, the entry for $\Box p$ before Figure 1).

A related result is the safety-liveness decomposition. For every nonempty
state set $S$ and every $P \subseteq S^\omega$, there exist $A$ and $B$ such that
$A$ is a safety property, $B$ is a liveness property, and $P = A \cap B$. Here
liveness means that every finite sequence of states has an infinite extension
satisfying the property (B. Alpern and
F. B. Schneider, "Defining liveness", *Information Processing Letters* 21(4),
1985, [author copy](https://www.cs.cornell.edu/info/people/fbs/publications/DefLiveness.pdf),
§§2-3, p. 182, and §4, Theorem 1, p. 184).

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)
- [Persistence of good and bad prefixes](persistence-of-good-and-bad-prefixes.md)
- [Safety and co-safety languages](safety-and-co-safety-languages.md)
- [Untimed monitorability of infinite-word languages](untimed-monitorability.md)
- [Monitorability of safety and co-safety languages](monitorability-of-safety-languages.md)
- [Monitorability of safety and co-safety formulas in LTL](monitorability-of-safety-ltl.md)
- [A finite automaton for non-bad prefixes of a safety language](automaton-for-non-bad-prefixes.md)
