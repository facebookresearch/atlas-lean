# Cluster characterization of one-transfer pairs

This page asks which pairs of different phylogenetic trees on the same labels arise as the reduced principal subtree and one reduced secondary subtree of a restricted LGT network. It asks how to recognize such pairs from the clusters of the two trees.

**LGT networks.** An LGT network on a label set $S$ is a rooted phylogenetic network $N = (V,E)$ on $S$ (a rooted directed acyclic graph whose leaves are bijectively labelled by $S$, with no elementary node, that is, no node of out-degree 1) with a partition $E = E_p \sqcup E_s$ such that $T_0(N) = (V, E_p)$ is a rooted tree with leaves labelled by $S$, the *principal subtree*. Arcs in $E_p$ are *principal* and arcs in $E_s$ *secondary*; each reticulation (node of in-degree at least 2) has exactly one principal incoming arc. A child reached by a principal arc is a *principal child*, and a path made of principal arcs is a *principal path*. A node is *principally elementary* if it has exactly one principal child. For a secondary arc $e = (u,h)$, the *secondary subtree* $T_e(N)$ is obtained from $T_0(N)$ by deleting the principal arc into $h$ and adding $e$. Write $\tilde T$ for the reduced tree: recursively delete unlabelled leaves (with their incoming arcs), then suppress elementary nodes; $\tilde T_0(N)$ and $\tilde T_e(N)$ are the *reduced principal* and *reduced secondary subtrees*.

**Restricted LGT networks.** $N$ is *restricted* if (a) no principal child of a principally elementary node is principally elementary; (b) the target of a secondary arc is never principally elementary; (c) for every secondary arc $(u,h)$ there is no principal path $u \leadsto h$; and (d) for every secondary arc $(u,h)$ with $z = \mathrm{LCA}_{T_0(N)}(u,h)$, the lowest common ancestor of $u$ and $h$ in $T_0(N)$, the principal path $z \leadsto h$ has some intermediate node that is not principally elementary.

**Trees and clusters.** A *phylogenetic tree* on $S$ is a rooted tree without elementary nodes whose leaves are bijectively labelled by $S$. The *cluster* of a node is the set of labels of the leaves below it. Write $C(T)$ for the set of clusters of $T$, ordered by inclusion. A *segment* of a poset is a chain such that every element of the poset lying between the ends of the chain also belongs to the chain. Two phylogenetic trees $T, T'$ on $S$ satisfy the *principal-secondary condition on clusters* if:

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

**Theorem.** Of the equivalent conditions on triples and on clusters, the one on clusters reads as follows: for two different phylogenetic trees $T \ne T'$ on the same labels, there is a restricted LGT network $N$ with a secondary arc $e$ such that $T = \tilde T_0(N)$ and $T' = \tilde T_e(N)$ if and only if $T$ and $T'$ satisfy the principal-secondary condition on clusters.

## Depends on

None.

## Proof depends on

- [Cluster system displaying a triplet](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/displays-triplet.md)
- [Triple characterization of one-transfer pairs](triple-characterization-of-one-transfer-pairs.md)

## Sources

- G. Cardona, J. C. Pons, F. Rosselló, "A reconstruction problem for a class of phylogenetic networks with lateral gene transfers", Algorithms for Molecular Biology 10 (2015) 28, Proposition 6, <https://doi.org/10.1186/s13015-015-0059-z>, PMCID PMC4683721.
