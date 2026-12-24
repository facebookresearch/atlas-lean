# False-positive bound for multipool testing

Let a population of $N$ samples, a pool size $n$ and a multiplicity $k$ be given (note $n \mid Nk$ follows automatically from double counting any $(N, n, k)$-multipool, so no separate divisibility premise is needed). An **$(N, n, k)$-multipool** is a collection of pools (subsets of the samples) such that (M1) every pool has exactly $n$ samples, (M2) every sample lies in exactly $k$ pools, and (M3) any two distinct samples lie together in at most one pool. All $Nk/n$ pools are tested once, in parallel, with an error-free test, and a sample is declared positive if and only if all $k$ of its pools test positive (combinatorial orthogonal matching pursuit decoding). Suppose each sample is infected independently with probability $\rho$.

**Proposition.** No infected sample is missed. A given uninfected sample is declared positive with probability $\big(1 - (1-\rho)^{n-1}\big)^{k}$, so the probability that a positive result is a false positive is

$$\frac{(1-\rho)\big(1 - (1-\rho)^{n-1}\big)^{k}}{\rho + (1-\rho)\big(1 - (1-\rho)^{n-1}\big)^{k}} .$$

**Theorem.** Let $n \ge 2$, $0 < \rho \le \tfrac12$ and $0 < \epsilon_{\mathrm{fp}} < 1$. If

$$k \;\ge\; \frac{\ln\frac{\epsilon_{\mathrm{fp}}}{1-\epsilon_{\mathrm{fp}}} + \ln\frac{\rho}{1-\rho}}{\ln\big(1 - (1-\rho)^{n-1}\big)},$$

then in every $(N, n, k)$-multipool strategy the probability that a positive result is a false positive is at most $\epsilon_{\mathrm{fp}}$.

## Remarks

The source's claims beyond the statement above. A multipool strategy needs $Nk/n$ tests, a factor $n/k$ fewer than testing every sample on its own (Täufer 2020, Section 3, after Theorem 1). With $n$ taken proportional to $1/\rho$, that is $n\rho \approx C$, $k$ grows only like the logarithm of the pool size $n$ (Täufer 2020, Section 3, Eq. (3.12) and the text around it).

## Sources

- M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive testing", Journal of Theoretical Biology 506 (2020) 110450, Definition 1, Eqs. (3.6)–(3.10) and Theorem 1, <https://doi.org/10.1016/j.jtbi.2020.110450>, PMCID PMC7428746.
