# Polynomial-time sub-Gaussian multivariate mean estimation via sum-of-squares SDP

Hopkins' degree-8 sum-of-squares semidefinite programming algorithm runs in time $O(n d) + (d \log(1/\delta))^{C_0}$ and outputs a rounded pseudo-expectation vector achieving the optimal Lugosi–Mendelson sub-Gaussian error rate under finite second moments alone.

Let $d \ge 1$ and $n \ge 1$ be integers. There exist universal constants $C_0, C_1, C_2 > 0$ such that for every $\delta > 2^{-n / C_2}$, there is an algorithm running in time $O(n d) + (d \log(1/\delta))^{C_0}$ (solving a degree-8 sum-of-squares relaxation over block means $Z_1, \dots, Z_k$ and outputting the first-moment vector $\hat{\mu}_\delta = \tilde{\mathbb{E}}[x]$ of the pseudo-distribution) such that for every random vector $X$ on $\mathbb{R}^d$ with mean $\mu$ and finite covariance $\Sigma$, given $n$ i.i.d. copies $X_1, \dots, X_n$,

$$
\mathbb{P}\left(\|\hat{\mu}_\delta - \mu\|_2 > C_1\left(\sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}} + \sqrt{\frac{\|\Sigma\|_{\mathrm{op}} \log(1/\delta)}{n}}\right)\right) \le \delta.
$$

This establishes the first polynomial-time algorithm matching the information-theoretic Lugosi–Mendelson rate under finite covariance alone.

## Depends on


- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [Sub-Gaussian optimality of the Lugosi–Mendelson median-of-means tournament](lugosi-mendelson-tournament-sub-gaussian-bound.md)
- [Pseudoexpectation of bounded degree](sos-pseudoexpectation.md)

## Proof depends on


- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [Sub-Gaussian optimality of the Lugosi–Mendelson median-of-means tournament](lugosi-mendelson-tournament-sub-gaussian-bound.md)
- [Single-block stability of the centrality SDP](hopkins-centrality-sdp-bounded-differences.md)
- [Quadratic dual certificate for certifiable centrality](hopkins-centrality-dual-certificate.md)
- [First-moment rounding for a pseudoexpectation](pseudoexpectation-first-moment-rounding.md)

## Expansion

1. **Certifiable centrality of the true mean (Lemma 2.8).** Single-block stability bounds the change in the SDP optimum by $1/k$. The remaining steps are to bound its expectation by $1/200$ via the $2\to1$ norm relaxation at radius $r=O(\sqrt{\operatorname{Tr}(\Sigma_Z)/k}+\sqrt{\|\Sigma_Z\|_{\mathrm{op}}})$, and to apply bounded-differences concentration to the independent block means. Together these give certifiable $(r,1/100)$-centrality of $\mu$ with probability at least $1-2^{-\Omega(k)}$. Here $\Sigma_Z$ is the covariance of a single block mean; for blocks of size $n/k$, it equals $(k/n)\Sigma$.

2. **Degree-8 identifiability (Section 4 and Appendices B–D).** The quadratic dual certificate is the starting point, not the distance bound. The remaining steps are to encode well-conditioned centrality witnesses and the auxiliary interval selectors, and to compare a candidate witness with the fixed witness for $\mu$ at degree 8. This comparison must account for the distinction between the true mean's $(r,1/100)$ certificate and the candidate system's $(r,1/10)$ witnesses. It must establish the $O(r)$ distance control for the certifiably central candidates represented in the search, in the stronger form $\tilde{\mathbb{E}}\|x-\mu\|_2^2=O(r^2)$ for feasible degree-8 pseudoexpectations (Lemma 4.5).

3. **Degree-8 search and first-moment rounding (Section 4).** The rounding inequality applies to the degree-2 restriction of the degree-8 pseudoexpectation, giving $\|\tilde{\mathbb{E}}[x]-\mu\|_2=O(r)$ once the pseudo-second-moment bound holds. The remaining algorithmic steps are to establish feasibility from the true mean's certificate and the condition that at most $k/100$ block means lie farther than $Cr$ from $\mu$, justify the polynomial-time search over the discretized certificate parameter and the corresponding degree-8 semidefinite programs, and remove the need to know the covariance-dependent radius (Appendix E).

4. **Block-mean regularity and final assembly (proof of Theorem 1.2).** Choose $k=c\log(1/\delta)$ with a sufficiently large universal $c$ and integer rounding. The restriction $\delta>2^{-n/C_2}$, with $C_2$ sufficiently large, permits $k\le n$. Discard at most $k-1$ samples to form $k$ disjoint blocks of size $\lfloor n/k\rfloor$; this retains at least half the samples, and averaging takes $O(nd)$ time. Apply Chebyshev's inequality to each block mean and a binomial tail bound to the number of exceptions: with probability at least $1-\exp(-\Omega(k))$, at most $k/100$ block means lie beyond a sufficiently large constant times $\sqrt{\operatorname{Tr}(\Sigma_Z)}$ from $\mu$. At the radius used in Lemma 2.8 this gives the regularity condition in item 3 with $C$ a sufficiently large constant times $k$. Use a union bound on regularity and certifiable centrality to obtain total failure probability at most $\delta$. Substituting the block covariance and the choice of $k$ gives the stated error rate; combining the cost of forming the block means with the polynomial cost of the SDP and the radius search gives the stated running time.

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, The Annals of Statistics 48(2) (2020), 1193–1213, Theorem 1.2, Lemma 2.8, and Section 4. <https://doi.org/10.1214/19-AOS1843>
