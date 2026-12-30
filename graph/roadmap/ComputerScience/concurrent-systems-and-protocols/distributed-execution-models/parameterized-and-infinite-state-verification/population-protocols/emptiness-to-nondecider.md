# Positive stable reachability reduces to failure of the decider property

A protocol is empty if no initial configuration can reach a $\top$-stable configuration. Call a protocol a decider if for every initial configuration $u$ there is an opinion $e\in\{\top,\bot\}$ such that every configuration reachable from $u$ can reach an $e$-stable configuration. For each fixed $\mathcal N$, there is an effective map from $\mathrm{PP}[\mathcal N]$ to itself sending a protocol $\mathcal P$ to a protocol $\mathcal P'$ that is a decider exactly when $\mathcal P$ is empty. The map preserves immediate observation.

If some original initial state has opinion $\top$, its one-agent configuration is $\top$-stable; in this case the map returns a fixed nondecider that uses only always-true immediate-observation rules. Otherwise, give each original initial state $a$ a distinct fresh copy $\bar a$ of opinion $\bot$, and use exactly those copies as the new initial states. Retain the original states, opinions and rules, and add a fresh state $s$ of opinion $\bot$. For each original initial state $a$ and each state $q$ of the enlarged protocol, add $(\bar a,q)\to(a,q)$. For each pair $q_1,q_2$ of enlarged states with at least one opinion $\bot$, add $(q_1,q_2)\to(q_1,s)$. All added rules use the always-true relation.

## Depends on

- [Population protocols over ordered agents](ordered-population-protocol.md)

## Proof depends on

None.

## Sources

- Michael Blondin, Michaël Cadilhac, Benjamin Courchesne, Lucie Guillou, Corto Mascle and Isa Vialard, "Population Protocols over Ordered Agents", ICALP 2026, doi:10.4230/LIPIcs.ICALP.2026.167, arXiv:2605.09937v1, Section 7.1, Lemma 35, p. 16; proof in Appendix A.9, pp. 32–33.
