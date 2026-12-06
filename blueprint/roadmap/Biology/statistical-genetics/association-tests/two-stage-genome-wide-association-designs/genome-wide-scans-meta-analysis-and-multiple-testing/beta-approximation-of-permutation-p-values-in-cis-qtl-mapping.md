# Beta approximation of permutation p-values in cis-QTL mapping

Let a molecular phenotype $P$ be measured in $N$ samples and let $G$ hold genotype dosages at the $L$ variants in its cis window. For each variant compute the nominal p-value of the Pearson correlation with $P$ (equivalently, of $\beta \ne 0$ in $P = \beta g + \varepsilon$), and let $p_n$ be the smallest. To correct for the $L$ correlated tests, repeat the scan for $R$ random permutations of $P$, keeping $G$ fixed so that LD is preserved, and record the smallest nominal p-value $p_1, \dots, p_R$ of each permutation.

- **Direct permutation p-value.** If $r$ of the permutation minima are at least as extreme as the observed one (ties counted), $p_d = (r + 1)/(R + 1)$, which can never fall below $1/(R+1)$.
- **Adaptive permutation p-value.** Permute until $B$ minima at least as extreme as the observed one (ties counted) are seen or $M$ permutations are done; then $p_a = (\min(r, B) + 1)/(\min(R, M) + 1)$.
- **Beta approximation.** If the $L$ tests were independent, the minimum of $L$ independent $\mathrm{Uniform}(0,1)$ p-values would follow $\mathrm{Beta}(1, L)$, with $\Pr(U \le p) = 1 - (1 - p)^L$ for $0 \le p \le 1$. FastQTL fits $U \sim \mathrm{Beta}(k, n)$ to the permutation minima by maximum likelihood,

$$\ell(k, n) = (k - 1)\sum_{r=1}^R \ln p_r + (n - 1)\sum_{r=1}^R \ln(1 - p_r) - R \ln B(k, n), \qquad B(k,n) = \frac{\Gamma(k)\Gamma(n)}{\Gamma(k+n)},$$

and reports the adjusted p-value $p_b = \Pr(U \le p_n)$ under the fitted law.

The per-phenotype values can then enter a genome-wide false discovery rate procedure such as Storey–Tibshirani across phenotypes.

## Remarks

Ongen et al. (Sections 2.5 and 3) report the following as empirical findings: LD makes the effective number of tests smaller than $L$; the fitted $n$ estimates the effective number of independent cis tests and $k$ stays near $1$, as expected for a minimum; and because $p_b$ uses the fitted tail rather than counting exceedances, it gives calibrated adjusted p-values far below $1/(R + 1)$ from a few hundred to a thousand permutations.

The source counts strictly: its $r$ is the number of null correlations stronger than the observed one, and its adaptive scheme permutes until $B$ such correlations are found (Ongen et al., Sections 2.3–2.4). Here, as in the Lean statement, ties count as extreme.

The source states the law of the minimum, not its distribution function: "we propose to model the smallest nominal $P$-value coming from $L$ tests performed in a permutation pass as a beta distributed random variable with shape parameters $k = 1$ and $n = L$" (Section 2.5). It leaves the range of $p$ implicit: its $p$ is a nominal $P$-value, in $[0, 1]$, and the statement above states that range.

The source fits both shapes rather than fixing them: "Instead of fixing the $k$ and $n$ parameters a priori, we use a more flexible approach in which the parameters are estimated by maximum likelihood" (Section 2.5), and it finds "the beta distribution captures well the redundancies between variants, a consequence of LD" (Section 3). The log-likelihood is that of $R$ independent $\mathrm{Beta}(k, n)$ observations.

In the Geuvadis European dataset the source finds that the fitted $n$ values "are consistently smaller than the actual number of variants being tested in cis"; that "the beta distribution is not a good fit for two genes out of the 13 703 tested", by a one-sample Kolmogorov–Smirnov test; that "the smallest adjusted $P$-value estimated using the GEUV_EUR dataset is in the order of $\sim 10^{-128}$"; and that, against an optimal 5% FDR eQTL set from 100 000 permutations, "using 500 permutations with the beta approximation, for example, has the same accuracy to recover the optimal set as the direct method using 1000 permutations" (Section 3).

## Expansion

Statement prerequisites:

- [Monte Carlo permutation p-value](../../../../../Probability/hypothesis-testing/permutation-tests/monte-carlo-permutation-pvalue.md)

## Sources

- H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December 2015), Sections 2.2–2.6 (Equations 1–5) and Section 3, <https://doi.org/10.1093/bioinformatics/btv722> (PMC4866519).
