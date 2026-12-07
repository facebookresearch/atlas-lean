# Almost no tree-child network is rankable

This page compares the number of tree-child networks with the number of those whose events can be ordered in time, when the networks grow large.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event*. The order $\prec$ respects descent: if a directed path that contains a tree edge leads from $u$ to $v$, then the event of $u$ comes before the event of $v$. A tree-child network *admits a ranking* if it is the underlying network of some RTCN, that is, if its events can be given such an order $\prec$.

**Proposition.** As the number of their vertices, or of their labeled leaves, tends to infinity, the fraction of tree-child networks that admit a ranking tends to $0$.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Proposition 1.8, <https://doi.org/10.48550/arXiv.2007.09701>.
