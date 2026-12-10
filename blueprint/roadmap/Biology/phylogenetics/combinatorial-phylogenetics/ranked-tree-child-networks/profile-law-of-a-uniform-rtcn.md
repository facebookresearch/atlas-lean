# Profile law of a uniform RTCN

This page asks for the law of the time-ordered sequence of branchings and reticulations of a ranked tree-child network drawn uniformly at random.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage). Its *profile* is $\mathbf q = (q_1,\dots,q_{\ell-1})$ with $q_k = 1$ if $U_k$ is a branching and $q_k = 0$ otherwise ($q_1 = 1$). A *uniform RTCN* is an RTCN drawn uniformly at random from all RTCNs on $\ell$ labeled leaves. A Bernoulli variable takes the value $1$ with probability $p$ and $0$ otherwise, and $\mathbb P$ denotes probability.

**Proposition.** The profile of a uniform RTCN is a vector of independent Bernoulli variables with $\mathbb P(q_k = 1) = 1/k$.

## Expansion

The number of RTCNs with profile $\mathbf q$ is the product over $k$ of $q_k + (k-1)(1-q_k)$, times a factor that does not depend on $\mathbf q$. The factor $q_k + (k-1)(1-q_k)$ is exactly the weight of a Feller coupling, which is why the profile has the law of the cycle-indicator sequence of a uniform permutation.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Corollary 2.7, <https://doi.org/10.48550/arXiv.2007.09701>.
