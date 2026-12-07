# Number of RTCNs with b branchings

This page counts the ranked tree-child networks on a fixed number of labeled leaves that have a given number of branching events.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage, so that $b + r = \ell - 1$, where $b$ and $r$ are its numbers of branchings and of reticulation events). Let $T_\ell = \ell!\,(\ell-1)!/2^{\ell-1}$, the number of ranked trees (RTCNs with no reticulation event) on $\ell$ labeled leaves. For integers $n$ and $b$, ${n \brack b}$ is the number of permutations of $\{1,\dots,n\}$ with $b$ cycles.

**Theorem.** Among RTCNs on $\ell$ labeled leaves, the number with $b$ branchings is $C_{\ell,b} = {\ell-1 \brack b}\,T_\ell$ (unsigned Stirling numbers of the first kind).

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Theorem 2.3, <https://doi.org/10.48550/arXiv.2007.09701>.
