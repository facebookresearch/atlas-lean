# Relaxed and restricted scenarios explain alike

This page compares two classes of reconciliations of dated gene and species trees. Relaxed scenarios allow horizontal transfers that leave no observable trace, while restricted scenarios forbid them. The question is which colored graph 3-partitions, built by comparing gene and species divergence times, each class explains.

**Setting.** For a rooted tree $T$, write $V(T)$, $E(T)$ and $L(T)$ for its vertices, edges and leaves, and $\mathrm{lca}_T(x,y)$ for the last common ancestor of $x$ and $y$ in $T$. Gene and species trees are planted: each has an extra root $0_T$ (resp. $0_S$) whose only child is the root proper. A *time map* for a rooted tree $T$ is a map $\tau_T : V(T) \to \mathbb{R}$ with $\tau_T(x) < \tau_T(y)$ whenever $x$ is a proper descendant of $y$. A *relaxed scenario* $\mathscr{S} = (T, S, \sigma, \mu, \tau_T, \tau_S)$ consists of a dated gene tree $(T,\tau_T)$, a dated species tree $(S,\tau_S)$, a leaf coloring $\sigma : L(T) \to M \subseteq L(S)$ and a map $\mu : V(T) \to V(S) \cup E(S)$ with the following properties. The planted roots correspond ($\mu(x) = 0_S$ if and only if $x = 0_T$). Leaves map to leaves with $\mu(x) = \sigma(x)$. We have $\tau_S(\mu(x)) = \tau_T(x)$ whenever $\mu(x) \in V(S)$, and $\tau_S(v) < \tau_T(x) < \tau_S(u)$ whenever $\mu(x) = uv \in E(S)$. No ancestry constraint is imposed, so horizontal gene transfer (HGT) is allowed.

For distinct genes $x, y \in L(T)$ compare the gene divergence time $\tau_T(\mathrm{lca}_T(x,y))$ with the species divergence time $\tau_S(\mathrm{lca}_S(\sigma(x),\sigma(y)))$. The pair $xy$ is an edge of the *later-divergence-time* graph $G_<$, the *equal-divergence-time* (EDT) graph $G_=$, or the *prior-divergence-time* (PDT) graph $G_>$ according as the comparison $\tau_T(\mathrm{lca}_T(x,y)) \;\{<,=,>\}\; \tau_S(\mathrm{lca}_S(\sigma(x),\sigma(y)))$ holds, respectively. Every unordered pair lies in exactly one of the three graphs, so $\mathscr{G}(\mathscr{S}) = (G_<, G_=, G_>, \sigma)$ is a *colored graph 3-partition* of $\binom{L}{2}$. Here $L = L(T)$, and $\binom{L}{2}$ is the set of unordered pairs of distinct elements of $L$.

In general, a *colored graph 3-partition* $\mathscr{G} = (G_<, G_=, G_>, \sigma)$ on a set $L$ consists of three edge-disjoint graphs on the vertex set $L$ together with a coloring $\sigma : L \to M$, such that every element of $\binom{L}{2}$ is an edge of exactly one of the three graphs. A scenario $\mathscr{S}$ *explains* $\mathscr{G}$ if $\mathscr{G}(\mathscr{S}) = \mathscr{G}$.

Vertices and edges of $S$ are ordered by ancestry in $S$, with an edge $uv$ lying below $u$ and above $v$. Two of them are *incomparable* if neither lies below the other. An *inner vertex* of $S$ is a vertex that is neither a leaf nor $0_S$. An edge $uv$ of $T$ is an *HGT edge* if $\mu(u)$ and $\mu(v)$ are incomparable in $S$. A leaf $x$ is a *witness* for a vertex $v$ of $T$ if $x$ descends from $v$ and the path from $v$ to $x$ has no HGT edge. A relaxed scenario is *restricted* if (S4) every vertex of $T$ has a witness, and if, for every $u$ with $\mu(u)$ an inner vertex of $S$, the following two conditions hold:

- (S5) $\mu(v)$ is a proper descendant of $\mu(u)$ for every child $v$ of $u$;
- (S6) there are leaves $x, y$, both witnesses for $u$, with $\mathrm{lca}_T(x,y) = u$ and $\mu(u) = \mathrm{lca}_S(\sigma(x),\sigma(y))$.

Condition (S4) excludes transfers whose donor lineage leaves no extant descendant (unobservable transfers).

**Theorem.** Let $\mathscr{G}$ be a colored graph 3-partition. Then $\mathscr{G}$ is explained by a relaxed scenario if and only if it is explained by a *restricted* scenario.

## Expansion

The restricted-scenario statement follows by modifying the top-down construction of a relaxed scenario explaining $\mathscr{G}$ so that every transfer leaves an observable descendant. That construction is a recursion over a species tree, which splits the genes at each species vertex.

## Sources

- David Schaller, Tom Hartmann, Manuel Lafond, Nicolas Wieseke, Peter F. Stadler and Marc Hellmuth, "Relative timing information and orthology in evolutionary scenarios", Algorithms for Molecular Biology 18 (2023), 16, <https://doi.org/10.1186/s13015-023-00240-4>; numbering as in arXiv:2212.02201: Theorem 13 (Section 6).
