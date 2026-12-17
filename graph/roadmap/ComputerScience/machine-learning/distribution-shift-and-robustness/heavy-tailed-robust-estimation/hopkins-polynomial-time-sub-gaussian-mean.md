# Polynomial-time sub-Gaussian multivariate mean estimation via sum-of-squares SDP

Hopkins' polynomial-time robust mean estimator achieves the Lugosi–Mendelson sub-Gaussian error rate under finite second moments alone. Its main case uses a degree-8 sum-of-squares relaxation and first-moment rounding.

Let $d\ge1$ and $n\ge1$ be integers. There exist universal constants $C_0,C_1,C_2>0$ such that for every $2^{-n/C_2}<\delta<1$ there is an algorithm running in time $O(nd)+(d\log(1/\delta))^{C_0}$ with the following guarantee. For every random vector $X$ on $\mathbb R^d$ with mean $\mu$ and finite covariance $\Sigma$, given $n$ i.i.d. copies $X_1,\ldots,X_n$, its estimate $\hat\mu_\delta$ satisfies

$$
\mathbb{P}\left(\|\hat{\mu}_\delta - \mu\|_2 > C_1\left(\sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}} + \sqrt{\frac{\|\Sigma\|_{\mathrm{op}} \log(1/\delta)}{n}}\right)\right) \le \delta.
$$

This establishes the first polynomial-time algorithm matching the information-theoretic Lugosi–Mendelson rate under finite covariance alone.

## Depends on


- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)
- [Pseudoexpectation of bounded degree](sos-pseudoexpectation.md)

## Proof depends on


- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [Expected two-to-one norm of a random matrix](tournament-bounds/expected-two-to-one-norm.md)
- [Single-block stability of the centrality SDP](hopkins-centrality-sdp-bounded-differences.md)
- [Quadratic dual certificate for certifiable centrality](hopkins-centrality-dual-certificate.md)
- [First-moment rounding for a pseudoexpectation](pseudoexpectation-first-moment-rounding.md)

## Expansion

For $\delta\ge1/2$, use the sample mean: its expected squared error is $\operatorname{Tr}(\Sigma)/n$, so Chebyshev's inequality suffices. For $\delta<1/2$ form the blocks in item 4. The unknown-radius search needs a zero-scale fallback: if all block means coincide, return their common value. When $\Sigma=0$, all observations equal $\mu$ almost surely. Do not invoke positive-radius centrality at radius zero. For $\Sigma\ne0$, the fallback is also accurate on the centrality event below: a common value farther than $r$ from $\mu$ would make every block exceed the threshold in the direction of that value.

1. **Certifiable centrality of the true mean (Lemma 2.8).** For $\Sigma\ne0$ let $\Sigma_Z=\Sigma/\lfloor n/k\rfloor$ be the covariance of each block mean. Take $r=C(\sqrt{\operatorname{Tr}(\Sigma_Z)/k}+\sqrt{\|\Sigma_Z\|_{\mathrm{op}}})$ with a sufficiently large universal $C>0$, so $r>0$. Use the $2\to1$ norm relaxation to bound the expected SDP optimum by $1/200$. Single-block stability bounds each change by $1/k$, so bounded-differences concentration gives certifiable $(r,1/100)$-centrality of $\mu$ with probability at least $1-2^{-\Omega(k)}$.

2. **Degree-8 identifiability (Section 4 and Appendices B–D).** The quadratic dual certificate is the starting point, not the distance bound. The remaining steps are to encode well-conditioned centrality witnesses and the auxiliary interval selectors, and to compare a candidate witness with the fixed witness for $\mu$ at degree 8. This comparison must account for the distinction between the true mean's $(r,1/100)$ certificate and the candidate system's $(r,1/10)$ witnesses. It must establish the $O(r)$ distance control for the certifiably central candidates represented in the search, in the stronger form $\tilde{\mathbb{E}}\|x-\mu\|_2^2=O(r^2)$ for feasible degree-8 pseudoexpectations (Lemma 4.5).

3. **Degree-8 search and first-moment rounding (Section 4).** The rounding inequality applies to the degree-2 restriction of the degree-8 pseudoexpectation, giving $\|\tilde{\mathbb{E}}[x]-\mu\|_2=O(r)$ once the pseudo-second-moment bound holds. The remaining algorithmic steps are to establish feasibility from the true mean's certificate and the condition that at most $k/100$ block means lie farther than $Cr$ from $\mu$, justify the polynomial-time search over the discretized certificate parameter and the corresponding degree-8 semidefinite programs, and remove the need to know the covariance-dependent radius (Appendix E).

4. **Block-mean regularity and final assembly (proof of Theorem 1.2).** For $2^{-n/C_2}<\delta<1/2$ choose $k=\lceil c\log(1/\delta)\rceil$ with a sufficiently large universal $c$. The restriction $\delta>2^{-n/C_2}$, with $C_2$ sufficiently large, permits $k\le n$. Discard at most $k-1$ samples to form $k$ disjoint blocks of size $\lfloor n/k\rfloor$; this retains at least half the samples, and averaging takes $O(nd)$ time. Apply Chebyshev's inequality to each block mean and a binomial tail bound to the number of exceptions: with probability at least $1-\exp(-\Omega(k))$, at most $k/100$ block means lie beyond a sufficiently large constant times $\sqrt{\operatorname{Tr}(\Sigma_Z)}$ from $\mu$. At the radius used in Lemma 2.8 this gives the regularity condition in item 3 with $C$ a sufficiently large constant times $k$. Use a union bound on regularity and certifiable centrality to obtain total failure probability at most $\delta$. Substituting the block covariance and the choice of $k$ gives the stated error rate; combining the cost of forming the block means with the polynomial cost of the SDP and the radius search gives the stated running time.

## Related topics

- [Sub-Gaussian error of the Lugosi–Mendelson radius estimator](tournament-bounds/radius-estimator-bound.md): the information-theoretic benchmark whose rate the algorithm matches.

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, The Annals of Statistics 48(2) (2020), 1193–1213, Theorem 1.2, Lemma 2.8, and Section 4. <https://doi.org/10.1214/19-AOS1843>
- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, [arXiv:1809.07425v4](https://arxiv.org/abs/1809.07425v4) (2019), Theorem 1.1, p. 3, for the Lugosi–Mendelson benchmark; §2.3, Definition 2.9 and Lemma 2.12, pp. 16–17, and the proof of Lemma 2.8, pp. 18–19, for the two-to-one norm estimate in the centrality argument.
