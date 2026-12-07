# Gaussian limit of uniform RTCN branchings

This page asks for the limit law of the number of branching events of a uniformly random ranked tree-child network, centered and scaled, when the number of leaves grows.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage). A *uniform RTCN* is an RTCN drawn uniformly at random from all RTCNs on $\ell$ labeled leaves. Let $B_\ell$ be the number of branchings of a uniform RTCN on $\ell$ labeled leaves. Here $\log$ is the natural logarithm, $\mathcal N(0,1)$ is the standard normal law, and $\Rightarrow$ denotes convergence in distribution.

**Theorem.** As $\ell \to \infty$, $(B_\ell - \log\ell)/\sqrt{\log\ell} \Rightarrow \mathcal N(0,1)$.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Corollary 2.7 (ii), <https://doi.org/10.48550/arXiv.2007.09701>.
