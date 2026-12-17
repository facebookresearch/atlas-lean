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

## Proof depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)
- [Sub-Gaussian optimality of the Lugosi–Mendelson median-of-means tournament](lugosi-mendelson-tournament-sub-gaussian-bound.md)

## Expansion

A complete expansion breaks Hopkins (2020) Theorem 1.2 into three modules:

1. **Certifiable centrality of the true mean (Lemma 2.8).** Show that with probability at least $1 - 2^{-\Omega(k)}$, the true mean $\mu$ is certifiably $(O(\sqrt{\operatorname{Tr}(\Sigma)/k} + \sqrt{\|\Sigma\|_{\mathrm{op}}}), 1/100)$-central with respect to the $k$ block means $Z_1, \dots, Z_k$.
2. **Degree-8 sum-of-squares identifiability proof.** Convert the dual SDP certificate of $\mu$'s certifiable centrality into a degree-8 sum-of-squares proof that any other certifiably $(r, 1/100)$-central point $x$ satisfies $\|x - \mu\|_2 \le O(r)$.
3. **Direct rounding via $\tilde{\mathbb{E}}[x]$.** Solve the degree-8 SoS program searching directly for a pseudo-distribution over certifiably central points $x$ (Section 4) and apply SoS Cauchy–Schwarz to prove $\|\tilde{\mathbb{E}}[x] - \mu\|_2 \le O(r)$.

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, The Annals of Statistics 48(2) (2020), 1193–1213, Theorem 1.2, Lemma 2.8, and Section 4. <https://doi.org/10.1214/19-AOS1843>
