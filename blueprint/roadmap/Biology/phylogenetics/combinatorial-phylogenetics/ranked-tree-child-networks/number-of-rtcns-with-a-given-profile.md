# Number of RTCNs with a given profile

This page counts the ranked tree-child networks on a fixed number of labeled leaves when the time-ordered sequence of their events, each a branching or a reticulation, is prescribed.

**Objects.** A *tree-child network* is a binary phylogenetic network (rooted DAG with tree vertices of in/out-degree $1/2$, reticulations of in/out-degree $2/1$, and leaves) in which every internal vertex has a child that is a tree vertex or a leaf. A *ranked tree-child network* (RTCN) on $\ell$ labeled leaves additionally orders its $\ell-1$ events $U_1 \prec \dots \prec U_{\ell-1}$ in time, each event being either a *branching* or a *reticulation event* (a branching whose new lineage is immediately merged into a contemporary lineage). Its *profile* is $\mathbf q = (q_1,\dots,q_{\ell-1})$ with $q_k = 1$ if $U_k$ is a branching and $q_k = 0$ otherwise ($q_1 = 1$). A *ranked tree* is an RTCN with no reticulation event.

**Theorem.** The number of RTCNs with profile $\mathbf q$ is
$$F(\mathbf q) = \prod_{k=1}^{\ell-1}\big(q_k + (k-1)(1-q_k)\big)\; T_\ell, \qquad T_\ell = \frac{\ell!\,(\ell-1)!}{2^{\ell-1}},$$
where $T_\ell$ is the number of ranked trees on $\ell$ labeled leaves.

## Expansion

Going back in time, the $k$-th event (counted from the root) acts on $k+1$ lineages: a branching corresponds to one of $\binom{k+1}{2}$ unordered pairs, a reticulation to choosing the pair that coalesces and one of the $k-1$ other lineages to absorb. Multiplying over events gives $F(\mathbf q)$.

## Sources

- François Bienvenu, Amaury Lambert and Mike Steel, "Combinatorial and stochastic properties of ranked tree-child networks", arXiv:2007.09701 (2020), Theorem 2.3, <https://doi.org/10.48550/arXiv.2007.09701>.
