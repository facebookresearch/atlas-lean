# Compatibility of thin binet sets is GI-hard

This page considers the computational complexity of deciding whether a set of arbitrary binets, which need not be binary or level-1 and has at most one binet per pair of leaves, is displayed by some phylogenetic network.

**Setting.** A **phylogenetic network** on $X$ is a rooted acyclic digraph whose leaves are bijectively labelled by $X$ and which has no vertex of in-degree one and out-degree one. A **binet** is a rooted phylogenetic network with exactly two leaves. A network $N$ on $X$ **displays** the binet $N|_{\{x,y\}}$ obtained by restricting to the two leaves, and it displays a set of binets if it displays each of them. A set of binets is **thin** if it has at most one binet per pair. A decision problem is **GI-hard** if it is at least as hard as the Graph Isomorphism problem (GI), that is, GI reduces to it in polynomial time.

**Theorem.** Deciding whether some network displays a given thin set of binets is GI-hard.

## Sources

- Leo van Iersel, Vincent Moulton, Eveline de Swart and Taoyang Wu, "Binets: fundamental building blocks for phylogenetic networks", arXiv:1701.08995 (2017), section "Complexity of Binet Compatibility", Theorem thm:gi, <https://doi.org/10.48550/arXiv.1701.08995>. Published version: Bulletin of Mathematical Biology 79 (2017) 1135–1154, <https://doi.org/10.1007/s11538-017-0275-4>.
