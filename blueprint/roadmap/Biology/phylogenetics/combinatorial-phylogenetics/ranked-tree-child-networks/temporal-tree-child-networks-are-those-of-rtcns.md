# Temporal tree-child networks are those of RTCNs

This page asks which tree-child networks can have their events ordered in time. It compares the networks that carry a consistent time-stamp function with the networks that underlie ranked tree-child networks.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event*. The order $\prec$ respects descent: if a directed path that contains a tree edge leads from $u$ to $v$, then the event of $u$ comes before the event of $v$. The *underlying network* of an RTCN is its tree-child network without the order $\prec$. A *reticulation edge* is an edge that ends at a reticulation vertex, and a *tree edge* is any other edge. Following the source, a binary phylogenetic network is *temporal* if there is a time-stamp function $t$ from its vertices to the real numbers with $t(u) = t(v)$ for every reticulation edge from $u$ to $v$, and $t(u) < t(v)$ for every tree edge from $u$ to $v$.

**Proposition.** A tree-child network is *temporal* if and only if it is the underlying network of some RTCN.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Proposition 1.6, <https://doi.org/10.48550/arXiv.2007.09701>.
