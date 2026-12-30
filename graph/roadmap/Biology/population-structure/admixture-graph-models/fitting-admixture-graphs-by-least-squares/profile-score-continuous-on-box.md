# The qpGraph profile over admixture proportions is continuous on a bounded length box

Fix finite sets $\iota$ and $E$ (statistics and edges), a number $k\in\mathbb N$ of admixture parameters, estimated statistics $f\in\mathbb R^\iota$, a symmetric positive definite real $\iota\times\iota$ matrix $Q$, and $L_{\max}>0$. Let $S_1$ be the [score](score-s1.md) with covariance $Q$ and estimated statistics $f$. For $\alpha\in[0,1]^k$ let $B(\alpha)$ be a real $\iota\times E$ matrix whose entries are polynomial functions of $\alpha$. Restrict the edge lengths to the fixed box $K=[0,L_{\max}]^E$, which does not depend on $\alpha$, and let

$$P_K(\alpha)=\sup_{\ell\in K}S_1(B(\alpha)\ell)$$

be the [profiled score](sup-score-s1-eq-sup-profile.md) with allowed lengths $K$. Then for every $\alpha\in[0,1]^k$ the supremum $P_K(\alpha)$ is attained at some $\ell\in K$; the function $P_K$ is continuous on $[0,1]^k$; and $P_K$ attains its maximum on $[0,1]^k$. Consequently some pair $(\alpha_*,\ell_*)\in[0,1]^k\times K$ maximizes $S_1(B(\alpha)\ell)$ over $[0,1]^k\times K$. No rank condition on $B(\alpha)$ is assumed. When $k=0$ or $E$ is empty, the corresponding cube or box is a one-point set, and the statement holds as written.

## Expansion

A full page proves the statement from three facts: the map $(\alpha,\ell)\mapsto S_1(B(\alpha)\ell)$ is continuous on $[0,1]^k\times K$ because the entries of $B(\alpha)$ are polynomials; [Berge's maximum theorem](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md), with the constant correspondence $\alpha\mapsto K$ on a nonempty compact set, makes $P_K$ continuous; and the [extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md), on the compact sets $K$ and $[0,1]^k$, gives the attainment clauses, and with the [reduction to the profile](sup-score-s1-eq-sup-profile.md) the joint maximizer. The statement says nothing about the uniqueness of a maximizing proportion or of maximizing lengths, nor about a profile over unbounded lengths; separate pages may treat these.

## Depends on

- [The qpGraph score S1](score-s1.md)
- [Profiling the edge lengths reduces the qpGraph fit to the admixture weights](sup-score-s1-eq-sup-profile.md)

## Proof depends on

- [Berge's maximum theorem: continuity of the value function](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- [N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck, T. Webster, D. Reich, *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093 (Materials and Methods, "Admixture graph fitting", eq. (6) and the paragraph after eq. (7))][patterson2012ancient], for the score $S_1$ and for fitting the edge lengths for given admixture weights before choosing the weights. The continuity and attainment statement is derived here.
