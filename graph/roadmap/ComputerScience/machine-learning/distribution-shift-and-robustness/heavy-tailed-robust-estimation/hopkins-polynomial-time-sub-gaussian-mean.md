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

- Prove that if $Z_1, \dots, Z_k$ are i.i.d. copies of a random vector with mean $\mu$ and covariance $\Sigma$, then with probability at least $1 - 2^{-\Omega(k)}$ the mean $\mu$ is certifiably $(O(\sqrt{\operatorname{Tr} \Sigma / k} + \sqrt{\|\Sigma\|}), 1/100)$-central with respect to $Z_1, \dots, Z_k$ (Hopkins, 2019, arXiv:1809.07425v4, Lemma 2.8 and its proof, pp. 15–19, with Appendix A, pp. 30–32).
- Prove that every certifiably $(r, p)$-central point $x$ has a witness: nonnegative numbers $\alpha_i, \beta_i, \gamma$ and a degree-2 sum-of-squares polynomial $\sigma$ satisfying the polynomial identity (4.1) in $b, v$ (stated without proof in Hopkins, 2019, arXiv:1809.07425v4, Lemma 4.2, p. 23).
- Prove that if moreover $\|Z_i - x\| \le C r$ for all but $q k$ of the $Z_i$, with $C \ge 1$, then such a witness exists for the identity (4.2) with $\gamma \in \{0, 1/100, \dots, k\}$ and each $\alpha_i \in \{0\} \cup [1/(100 C r), 4k/r]$ (Hopkins, 2019, arXiv:1809.07425v4, Lemma 4.3, pp. 23–24, and its proof in Appendix C, pp. 34–37).
- Prove that if $\mu$ is certifiably $(r, 1/10)$-central, then every degree-8 pseudodistribution $\tilde{\mathbb E}$ satisfying the polynomial system $\mathcal A$ of Definition 4.4 has $\tilde{\mathbb E} \|x - \mu\|^2 = O(r^2)$ (Hopkins, 2019, arXiv:1809.07425v4, Lemma 4.5, p. 25, and its proof in Appendices B and D, pp. 32–34 and 37–39).
- Prove that for each degree $D$ a degree-$D$ pseudodistribution satisfying a feasible system of $m$ polynomial inequalities in $N$ variables, with coefficients of bit complexity at most $(mN)^{O(D)}$ and containing a constraint $\|x\|^2 \le M$ for a positive constant $M$, up to additive error $2^{-(mN)^D}$ in each inequality, can be found in time $(mN)^{O(D)}$ (stated without proof in Hopkins, 2019, arXiv:1809.07425v4, Theorem 3.7, p. 21).
- Prove that every degree-2 pseudodistribution satisfies $\|\tilde{\mathbb E} x - \mu\|^2 \le \tilde{\mathbb E} \|x - \mu\|^2$ (Hopkins, 2019, arXiv:1809.07425v4, Fact 3.8 and its proof, p. 21).
- Prove that the algorithm median-sdp runs in time $(d k \log C)^{O(1)}$ and, when $\mu$ is certifiably $(r, 1/100)$-central and at most $k/100$ of the $Z_i$ have $\|Z_i - \mu\| > C r$, returns $\hat\mu = \tilde{\mathbb E} x$ with $\|\mu - \hat\mu\| = O(r)$ (Hopkins, 2019, arXiv:1809.07425v4, Lemma 4.1, p. 22, and its proof, pp. 25–26).
- Prove that, given $r$, applying median-sdp with $C = O(k)$ to the $k = c \log(1/\delta)$ block means of the sample, for a large enough constant $c$, returns $\hat\mu$ with $\|\mu - \hat\mu\| = O(\sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{\|\Sigma\| \log(1/\delta) / n})$ except with probability $2^{-\Omega(k)}$ (Hopkins, 2019, arXiv:1809.07425v4, proof of Theorem 1.2, p. 22).
- Prove that if $\mu$ is certifiably $(r', 1/100)$-central and at most $k/100$ of the $Z_i$ have $\|Z_i - \mu\| > C r'$, then median-sdp run with parameter $r$ returns $x$ with $\|\mu - x\| = O(r)$ when $r'/2 \le r \le 2r'$, and otherwise returns $x$ with $\|\mu - x\| \le O(r + r')$ or rejects (stated without proof in Hopkins, 2019, arXiv:1809.07425v4, Appendix E, Lemma E.1, p. 40).
- Prove that, for $r^* = \sqrt{\operatorname{Tr} \Sigma / n} + \sqrt{\|\Sigma\| \log(1/\delta) / n}$ and $r_0$ the radius of the smallest ball containing at least $0.8k$ of the block means, if $r_0 \in [c_1 r^*, C_1 \log(1/\delta)\, r^*]$ then a binary search over $r \in [c_2 r_0 / k, C_2 r_0]$, for suitable constants $c_1, C_1, c_2, C_2$, finds with the refined median-sdp an $r \in [r^*/2, 2r^*]$ (stated without proof in Hopkins, 2019, arXiv:1809.07425v4, Appendix E, p. 40).

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, The Annals of Statistics 48(2) (2020), 1193–1213, Theorem 1.2, Lemma 2.8, and Section 4. <https://doi.org/10.1214/19-AOS1843>
- arXiv:1809.07425v4 (2019), read; published as S. B. Hopkins, *The Annals of Statistics* 48(2) (2020), 1193–1213. The step locators follow this version.
