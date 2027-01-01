# Continuity and joint attainment of the bounded profile

Let $\iota$ and $E$ be finite sets of statistics and edges, respectively. Fix estimated statistics $f\in\mathbb R^\iota$, a symmetric positive definite real $\iota\times\iota$ covariance matrix $Q$, a number $k\in\mathbb N$ of admixture parameters and $L_{\max}>0$. For each $\alpha$ in the weight cube $A=[0,1]^k$, let $B(\alpha)$ be a real $\iota\times E$ matrix whose entries are polynomial functions of $\alpha$. No rank condition is imposed on $B(\alpha)$.

Use the same length box $K=[0,L_{\max}]^E$ for every $\alpha$. The [profile](sup-score-s1-eq-sup-profile.md) of the [qpGraph score](score-s1.md) over this box is

$$
P_K(\alpha)=\sup_{\ell\in K} S_1(B(\alpha)\ell).
$$

Then $P_K$ is real-valued and continuous on $A$. It attains its maximum at some $\alpha_*\in A$, and there is an $\ell_*\in K$ such that

$$
P_K(\alpha_*)=S_1(B(\alpha_*)\ell_*)=
\max_{(\alpha,\ell)\in A\times K} S_1(B(\alpha)\ell).
$$

This includes $k=0$ and empty $E$, when the corresponding cube or box is a singleton, and empty $\iota$, when the profile is zero.

## Depends on

- [The qpGraph score S1](score-s1.md)
- [Profiling the edge lengths reduces the qpGraph fit to the admixture weights](sup-score-s1-eq-sup-profile.md)

## Proof depends on

- [Attainment over a fixed edge-length box](attainment-over-a-fixed-edge-length-box.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Berge's maximum theorem: continuity of the value function](../../../../Topology/ordered-topological-spaces/hemicontinuity-of-set-valued-maps/berge-maximum-continuous-value.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Distinguish continuity of the value for the constant feasible set $K$ from attainment of the outer maximum and the [reduction to the profile](sup-score-s1-eq-sup-profile.md). The result asserts neither uniqueness nor a continuous choice of maximizing lengths. It makes no claim about unbounded lengths.

## Sources

- [N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck, T. Webster, D. Reich, *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093 (Materials and Methods, "Admixture graph fitting", eq. (6) and the paragraph after eq. (7))][patterson2012ancient] (not read; unverified), for the score $S_1$ and for fitting the edge lengths for given admixture weights before choosing the weights.
- Continuity and attainment for the bounded profile and the existence of a joint maximizer are derived here.
