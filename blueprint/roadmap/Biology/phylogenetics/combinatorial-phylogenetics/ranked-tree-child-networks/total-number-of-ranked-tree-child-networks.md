# Total number of ranked tree-child networks

This page counts all ranked tree-child networks on a fixed number of labeled leaves, whatever their sequence of branching and reticulation events.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage).

**Theorem.** Counting all profiles, the total number of RTCNs with $\ell \ge 2$ labeled leaves is
$$C_\ell = \frac{\ell!\,\big((\ell-1)!\big)^2}{2^{\ell-1}}.$$

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Corollary 2.4, <https://doi.org/10.48550/arXiv.2007.09701>.
