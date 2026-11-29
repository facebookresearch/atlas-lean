# Normalization versus regularization of phylogenetic networks

**Setting.** A *network* on $X$ is a rooted DAG with leaf set $X$. A vertex $v$ is *visible* if some leaf $x$ has every root-to-$x$ path passing through $v$; $\mathrm{vis}(N)$ is the set of visible vertices and $\overline{\mathrm{vis}}(N)$ its complement. A network is *normal* if it is tree-child and shortcut-free, equivalently shortcut-free with all vertices visible; *strongly normal* if moreover no vertex has exactly one child.

**Normalization.** $\mathrm{cov}(N)$ is the DAG on $\mathrm{vis}(N)$ with an arc $u \to v$ whenever $v \prec_N u$, with shortcuts removed; $\mathrm{norm}(N)$ suppresses the in-degree-1, out-degree-1 vertices of $\mathrm{cov}(N)$. Those suppressed vertices form the set $\mathrm{dvis}(N)$ of *dispensably visible* vertices. Regularization $\mathrm{reg}_i$ is defined via LCA vertices as in the companion article.

**Theorem.**
1. $\mathrm{norm}(N) = \mathrm{cov}(N) \ominus \mathrm{dvis}(N) = (N \ominus \overline{\mathrm{vis}}(N))^- \ominus \mathrm{dvis}(N) = \bigl(N \ominus (\overline{\mathrm{vis}}(N) \cup \mathrm{dvis}(N))\bigr)^-$, and $\mathrm{norm}(N)$ is a normal network on $X$ with vertex set $\mathrm{vis}(N) \setminus \mathrm{dvis}(N)$ whose ancestor order is the restriction of that of $N$.
2. For a normal network $N$ on $X$ with $|X| \ge 2$, $\mathrm{reg}(N)$ is a normal phylogenetic network on $X$, and $\mathrm{reg}(N) = N$ iff $N$ is regular iff $N$ is strongly normal iff $\mathrm{reg}_i(N) = N$ for all $2 \le i \le |X|$. Moreover a network is strongly normal iff it is normal and $2$-lca-relevant iff it is normal and lca-relevant.
3. For every network $N$ and $i \ge 2$, $\mathrm{norm}(N) = \mathrm{reg}_i(N)$ iff $\mathrm{vis}(N) \setminus \mathrm{dvis}(N)$ equals the set of $k$-lca vertices ($k \le i$) of $N$. For $i = |X|$ this can be tested in polynomial time in $|V(N)|$ (Corollary 4.8). For each fixed constant $i$ a polynomial test follows by the same argument (derived here, not stated in the source): $\mathrm{vis}(N) \setminus \mathrm{dvis}(N)$ is read off from $\mathrm{norm}(N)$, which is computable in polynomial time as in the proof of Corollary 4.8, $\mathrm{reg}_i(N)$ and hence its vertex set of $k$-lca vertices ($k \le i$) is constructible in polynomial time (Proposition 3.9), and the two vertex sets are compared directly. With $k$ part of the input, testing $k$-lca-relevance is NP-complete (Lindeberg and Hellmuth, cited in the source's Section 3).

The hypothesis $|X| \ge 2$ in item 2 corrects the source's Proposition 3.9, Theorem 3.14, which prints "Let $N$ be a normal network on $X$. Then, $\mathrm{reg}(N)$ is a normal phylogenetic network on $X$. In particular, the following statements are equivalent", with statement 4 reading "$\mathrm{reg}_i(N) = N$ for all $i \in \{2,\dots,|X|\}$". For $|X| = 1$ the index range is empty, so statement 4 holds vacuously, and the proof's last step, that statement 4 implies statement 1 because $\mathrm{reg}(N) = \mathrm{reg}_{|X|}(N)$, uses an $i = |X| \ge 2$ that does not exist. Concretely, for $X = \{x\}$ the network with the single arc $\rho \to x$ is normal (tree-child and shortcut-free), satisfies statement 4 vacuously, but is not strongly normal ($\rho$ has exactly one child), and $\mathrm{reg}(N)$ is the single vertex $x$, since $\rho$ is not the LCA of $\{x\}$; so $\mathrm{reg}(N) \ne N$.

## Depends on

- [Regularization of a DAG via LCA clusters](regularization-of-a-dag-via-lca-clusters.md)

## Expansion

Both constructions delete a vertex set with $\ominus$ and then strip shortcuts; they differ only in which vertices survive: visibility (a vertex is the unique gateway to some leaf) for normalization versus being a unique LCA of a small leaf set for regularization. Writing both as $\ominus$-deletions reduces their comparison to comparing vertex sets, which yields the equivalences in item 3. Neither dominates: there are networks $N_1, N_2$ on three leaves with $\mathrm{reg}(N_1) = \mathrm{norm}(N_2)$ but $\mathrm{norm}(N_1) = \mathrm{reg}(N_2)$ a different tree.

## Sources

- Marc Hellmuth, Anna Lindeberg and Vincent Moulton, "Regularizing and Normalizing DAGs and Phylogenetic Networks", *Bulletin of Mathematical Biology* 88(11) (2026), 209, Theorems 2.4, 3.14, 4.4 and 4.6, Propositions 3.11 and 4.5, Corollaries 4.7 and 4.8, <https://doi.org/10.1007/s11538-026-01783-4> (preprint arXiv:2605.21725).
