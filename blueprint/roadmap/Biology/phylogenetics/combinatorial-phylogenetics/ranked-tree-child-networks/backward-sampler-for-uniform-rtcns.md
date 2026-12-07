# Backward sampler for uniform RTCNs

This page describes a backward-in-time procedure that merges labeled lineages step by step, and asks which law it gives on ranked tree-child networks.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage). A *uniform RTCN* is an RTCN drawn uniformly at random from all RTCNs on $\ell$ labeled leaves. Going back in time, a *coalescence of two lineages* merges them into one lineage (a branching), and a *reticulation of three lineages* lets two of them coalesce while the third is absorbed (a reticulation event). Here $k+1$ is the current number of lineages.

**Proposition.** Start from $\ell$ labeled lineages; while $k+1 \ge 2$ lineages remain, choose uniformly among all $\binom{k+1}{2}$ coalescences of two lineages and all $(k-1)\binom{k+1}{2}$ reticulations of three lineages. The result is a uniform RTCN.

## Expansion

Going back in time, the $k$-th event (counted from the root) acts on $k+1$ lineages: a branching corresponds to one of $\binom{k+1}{2}$ unordered pairs, a reticulation to choosing the pair that coalesces and one of the $k-1$ other lineages to absorb.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Proposition 2.6, <https://doi.org/10.48550/arXiv.2007.09701>.
