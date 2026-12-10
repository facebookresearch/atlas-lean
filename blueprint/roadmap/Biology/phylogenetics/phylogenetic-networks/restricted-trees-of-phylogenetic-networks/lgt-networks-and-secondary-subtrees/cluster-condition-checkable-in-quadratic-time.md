# Cluster condition checkable in quadratic time

This page concerns the cost of testing whether two phylogenetic trees on the same labels satisfy the condition on clusters that recognizes the pairs of trees arising from a single lateral transfer in a restricted LGT network.

A *phylogenetic tree* on a label set $S$ is a rooted tree without elementary nodes (nodes of out-degree 1) whose leaves are bijectively labelled by $S$. The *cluster* of a node is the set of labels of the leaves below it. Write $C(T)$ for the set of clusters of $T$, ordered by inclusion. A *segment* of a poset is a chain such that every element of the poset lying between the ends of the chain also belongs to the chain. Two phylogenetic trees $T, T'$ on $S$ satisfy the *principal-secondary condition on clusters* if:

- (a) the symmetric difference of $C(T)$ and $C(T')$ can be written as follows: there exist $k, l \ge 1$ such that
    - $C(T) \setminus C(T')$ consists (at most) of two maximal disjoint segments in $C(T)$, $U_k \subsetneq \cdots \subsetneq U_1$ and $W_{l_0} \subsetneq \cdots \subsetneq W_1$, with $l - 1 \le l_0 \le l$;
    - $C(T') \setminus C(T)$ consists (at most) of two maximal disjoint segments in $C(T')$, $U'_{k_0} \subsetneq \cdots \subsetneq U'_1$ and $W'_l \subsetneq \cdots \subsetneq W'_1$, with $k - 1 \le k_0 \le k$;
    - if $l = 1$ and $l_0 = l - 1$ (respectively, if $k = 1$ and $k_0 = k - 1$), the chain $W_{l_0} \subsetneq \cdots \subsetneq W_1$ (respectively, $U'_{k_0} \subsetneq \cdots \subsetneq U'_1$) does not exist, and then $C(T) \setminus C(T')$ (respectively, $C(T') \setminus C(T)$) consists only of the other segment;
    - if $C(T) \setminus C(T')$ (respectively, $C(T') \setminus C(T)$) consists of two maximal disjoint segments, then $U_1 \cap W_1 = \emptyset$ (respectively, $U'_1 \cap W'_1 = \emptyset$);
- (b) the minimal elements of these chains satisfy $U_k \cap W'_l \in C(T) \cap C(T')$; write $B = U_k \cap W'_l$;
- (c) $A_k = U_k \setminus B$ satisfies $A_k \in C(T')$; if $k_0 = k - 1$, then $A_k \in C(T)$; if $k_0 = k$, then $U'_k = A_k \notin C(T)$;
- (d) $C_l = W'_l \setminus B$ satisfies $C_l \in C(T)$; if $l_0 = l - 1$, then $C_l \in C(T')$; if $l_0 = l$, then $W_l = C_l \notin C(T')$;
- (e) if $k > 1$, then $A_k \subsetneq U'_{k-1}$, and, setting $U'_k = A_k$ (even when $k_0 = k - 1$), $U_i \setminus U_{i+1} = U'_i \setminus U'_{i+1}$ for every $i = 1, \dots, k - 1$;
- (f) if $l > 1$, then $C_l \subsetneq W_{l-1}$, and, setting $W_l = C_l$ (even when $l_0 = l - 1$), $W_i \setminus W_{i+1} = W'_i \setminus W'_{i+1}$ for every $i = 1, \dots, l - 1$.

Write $n = |S|$ for the number of labels.

**Proposition.** For phylogenetic trees $T, T'$ on $S$, whether $T$ and $T'$ satisfy the principal-secondary condition on clusters can be checked in $O(n^2)$ time for $n = |S|$.

## Depends on

- [Cluster characterization of one-transfer pairs](cluster-characterization-of-one-transfer-pairs.md)

## Proof depends on

None.

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, remark following Proposition 6, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
