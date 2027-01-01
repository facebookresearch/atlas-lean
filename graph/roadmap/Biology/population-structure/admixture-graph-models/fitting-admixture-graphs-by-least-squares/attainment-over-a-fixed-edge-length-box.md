# Attainment over a fixed edge-length box

Let $\iota$ and $E$ be finite sets of statistics and edges, respectively. Fix estimated statistics $f\in\mathbb R^\iota$, a symmetric positive definite real $\iota\times\iota$ covariance matrix $Q$, a number $k\in\mathbb N$ of admixture parameters and $L_{\max}>0$. Give the weight cube $A=[0,1]^k$ and the fixed length box $K=[0,L_{\max}]^E$ their usual subspace topologies.

For $\alpha\in A$ let $B(\alpha)$ be a real $\iota\times E$ matrix whose entries are polynomial functions of $\alpha$. No rank condition is imposed on $B(\alpha)$. The [qpGraph score](score-s1.md) of the predicted statistics is

$$
S_1(B(\alpha)\ell)=-\frac{1}{2}\bigl(B(\alpha)\ell-f\bigr)^\top Q^{-1}\bigl(B(\alpha)\ell-f\bigr).
$$

This score is jointly continuous in $(\alpha,\ell)$ on $A\times K$. For each $\alpha\in A$ there is an $\ell_*\in K$ such that

$$
S_1(B(\alpha)\ell_*)=\sup_{\ell\in K} S_1(B(\alpha)\ell).
$$

When $k=0$ the cube is a singleton. When $E$ is empty the box is a singleton and the prediction is zero. When $\iota$ is empty the score is identically zero.

## Depends on

- [The qpGraph score S1](score-s1.md)

## Proof depends on

- [Continuity of multivariate monomials](../../../../Analysis/harmonic-analysis/integral-transforms/hausdorff-moment-problem/continuous-monomial.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

Separate continuity in both variables from attainment on each section with the weights fixed.

## Sources

- [N. Patterson, P. Moorjani, Y. Luo, S. Mallick, N. Rohland, Y. Zhan, T. Genschoreck, T. Webster, D. Reich, *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093 (eq. (6))][patterson2012ancient] (not read; unverified), for the score $S_1$.
- Joint continuity and attainment on the fixed box are derived here.
