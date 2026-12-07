# Uniform RTCN branchings as permutation cycles

This page compares the number of branching events of a ranked tree-child network drawn uniformly at random with a classical statistic of random permutations.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage). Its *profile* is $\mathbf q = (q_1,\dots,q_{\ell-1})$ with $q_k = 1$ if $U_k$ is a branching and $q_k = 0$ otherwise. A *uniform RTCN* is an RTCN drawn uniformly at random from all RTCNs on $\ell$ labeled leaves. Let $B_\ell$ be the number of branchings of a uniform RTCN on $\ell$ labeled leaves, that is, $B_\ell = q_1 + \dots + q_{\ell-1}$ for its profile. A uniform permutation of $\{1,\dots,\ell-1\}$ is one drawn uniformly at random among the $(\ell-1)!$ permutations of that set. This page builds on [Profile law of a uniform RTCN](profile-law-of-a-uniform-rtcn.md).

**Proposition.** The number of branchings $B_\ell$ is thus distributed as the number of cycles of a uniform permutation of $\{1,\dots,\ell-1\}$.

## Expansion

The weight $q_k + (k-1)(1-q_k)$ that each event contributes to the count of RTCNs with profile $\mathbf q$ is exactly the weight of a Feller coupling, which is why the profile has the law of the cycle-indicator sequence of a uniform permutation.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Corollary 2.7, <https://doi.org/10.48550/arXiv.2007.09701>.
