# Isomorphic path copies in the cumomer cascade

**Setting.** Pools $P_0, P_1, \dots$ are finite sets of atom positions. A reaction sequence of length $\ell \ge 1$ is given, for each step $i < \ell$, by a transported domain $D_i \subseteq P_i$ and an injective atom map $f_i$ with $f_i(D_i) \subseteq P_{i+1}$. A cumomer is its finite set of labeled positions, the other positions being wildcards, and its weight is the number of labeled positions. The copy of a set $T$ of positions is $T_0 = T$, $T_{i+1} = f_i(T_i)$ ([copy node](copy-node.md)), with cumomer nodes $(P_i, T_i)$ ([copy vertex](copy-vertex.md)). The carried fragment $S$ is the set of positions $x \in P_0$ with $\{x\}_i \subseteq D_i$ for every $i < \ell$ ([carried fragment](carried-fragment.md)), and the width of the sequence is $s = |S|$. On weight level $k$, the edges of step $i$ are the pairs $(U, f_i(U))$ for the $k$-element subsets $U$ of $D_i$ ([step edges](step-edges.md)). An isomorphic copy of the reaction sequence on level $k$ is a $k$-element subset $T$ of $P_0$ such that $T_i$ is a $k$-element subset of $P_i$ for every $i \le \ell$ and $(T_i, T_{i+1})$ is an edge of step $i$ on level $k$ for every $i < \ell$ ([chain starters](chain-starters.md)); the copies on all positive levels are the nonempty subsets $T$ of $P_0$ that are copies on level $|T|$ ([all chains](all-chains.md)).

**Theorem (isomorphic paths).** Then:

- for every $k \ge 1$, the copies on level $k$ are exactly the $k$-element subsets of $S$; for each such subset $T$, $T_i$ is a $k$-element subset of $P_i$ for every $i \le \ell$, and $(T_i, T_{i+1})$ is an edge of step $i$ on level $k$ for every $i < \ell$;
- for $1 \le k \le s$ there are $\binom{s}{k}$ copies on level $k$; the copies on all positive levels are the nonempty subsets of $S$, and there are $2^s - 1$ of them; there is no copy on any level $k > s$;
- if the pools $P_0, \dots, P_\ell$ are pairwise distinct, then for every $k \ge 1$ the nodes $(P_0, T_0), \dots, (P_\ell, T_\ell)$ of each copy $T$ on level $k$ are pairwise distinct, and for $1 \le k \le s$ two distinct copies $T \ne U$ on level $k$ share no node: $(P_i, T_i) \ne (P_j, U_j)$ for all $i, j \le \ell$;
- if $P_\ell = P_0$, the pools $P_0, \dots, P_{\ell - 1}$ are pairwise distinct and $\{x\}_\ell = \{x\}$ for every $x \in S$, then for every $k \ge 1$ each copy $T$ on level $k$ is closed, $(P_\ell, T_\ell) = (P_0, T_0)$, and its nodes $(P_0, T_0), \dots, (P_{\ell - 1}, T_{\ell - 1})$ are pairwise distinct, and for $1 \le k \le s$ two distinct copies $T \ne U$ on level $k$ share none of these nodes: $(P_i, T_i) \ne (P_j, U_j)$ for all $i, j < \ell$.

## Remarks

**The source's version.** Weitzel, Wiechert and Nöh (2007), section "Isomorphic subgraphs within the cascade", Lemma 3: the induced paths are "copies" of the original reaction sequence and "do not share common cumomer nodes (i.e. disjoint isomorphic paths)".

## Expansion

Every $k$-subset of the $s$ transported positions defines a cumomer in $P_0$ whose labeled atoms are carried along the whole sequence; following it step by step gives a copy of the reaction path on level $k$, and different subsets give disjoint cumomer nodes. Summing $\binom{s}{k}$ over $k$ gives $2^s-1$. Above level $s$ a copy would need more than $s$ labeled positions to survive every step, but some step of the sequence then splits off a labeled atom, and the translation rules route such weight-violating transitions to the sink.

Statement prerequisites:

- [Edge counts on the weight levels of the cumomer cascade](edge-counts-on-the-weight-levels-of-the-cumomer-cascade.md)

## Sources

- M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling networks", BMC Bioinformatics 8 (2007) 315. <https://doi.org/10.1186/1471-2105-8-315>, PMCID PMC2233644. Definitions 1, 2 and 4–6; subsections "Isotopomer networks" and "Cumomer networks"; sections "The cumomer cascade" and "Isomorphic subgraphs within the cascade" (Lemma 3); Appendix B, "Proof of lemma 3"; subsection "Isomorphic SCCs" of the *E. coli* example.
