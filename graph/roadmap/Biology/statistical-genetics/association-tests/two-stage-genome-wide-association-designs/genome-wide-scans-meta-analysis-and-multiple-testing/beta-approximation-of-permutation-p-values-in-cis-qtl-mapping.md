# Beta approximation of permutation p-values in cis-QTL mapping

Let a molecular phenotype $P$ be measured in $N$ samples and let $G$ hold genotype dosages at the $L$ variants in its cis window. For each variant compute the nominal p-value of the Pearson correlation with $P$ (equivalently, of $\beta \ne 0$ in $P = \beta g + \varepsilon$), and let $p_n$ be the smallest. To correct for the $L$ correlated tests, repeat the scan for $R$ random permutations of $P$, keeping $G$ fixed so that LD is preserved, and record the smallest nominal p-value $p_1, \dots, p_R$ of each permutation.

- **Direct permutation p-value.** If $r$ of the $R$ permutations give a correlation stronger than the observed one, then $p_d = \frac{r+1}{R+1}$, which cannot be smaller than $1/(R+1)$.
- **Adaptive permutation p-value.** Permute $P$ until $B$ correlations stronger than the observed one are found, or $M$ permutations are done; with $R$ the number of permutations done and $r$ the number of them that give a correlation stronger than the observed one, $p_a = \frac{\min(r,B)+1}{\min(R,M)+1}$.
- **Beta approximation.** If the $L$ tests were independent, the minimum of $L$ independent $\mathrm{Uniform}(0,1)$ p-values would follow $\mathrm{Beta}(1, L)$, with $\Pr(U \le p) = 1 - (1 - p)^L$ for $0 \le p \le 1$. LD makes the effective number of tests smaller than $L$, so FastQTL fits $U \sim \mathrm{Beta}(k, n)$ to the permutation minima by maximum likelihood,

$$\ell(k, n) = (k - 1)\sum_{r=1}^R \ln p_r + (n - 1)\sum_{r=1}^R \ln(1 - p_r) - R \ln B(k, n), \qquad B(k,n) = \frac{\Gamma(k)\Gamma(n)}{\Gamma(k+n)},$$

and reports the adjusted p-value $p_b = \Pr(U \le p_n)$ under the fitted law.

The fitted $n$ estimates the effective number of independent cis tests and $k$ stays near $1$, as expected for a minimum. Because $p_b$ uses the fitted tail rather than counting exceedances, it gives calibrated adjusted p-values far below $1/(R + 1)$ from a few hundred to a thousand permutations, and the per-phenotype values can then enter a genome-wide false discovery rate procedure such as Storey–Tibshirani across phenotypes.

## Remarks

**The source's version.** Ongen et al. write: "More formally, if $r$ correlations in the null distribution are found to be stronger than the observed, significance of the QTL candidate is assessed by calculating the following empirical adjusted $P$-value $p_d$ of association (Phipson and Smyth, 2010):" $p_d=\frac{r+1}{R+1}$ (1). "By definition, such an adjusted $P$-value cannot be smaller than $1/(R+1)$" (Section 2.3). For the adaptive scheme: "this adaptive scheme permutes $P$ until a given number $B$ (typically 100) of null correlations stronger than the observed one are found. To prevent this strategy running too long for the most significant variant–phenotype pairs, the algorithm cannot perform more than $M$ (typically 100 000) permutations in total. Then, an adjusted $P$-value of association for a candidate QTL is derived using:" $p_a=\frac{\min(r,B)+1}{\min(R,M)+1}$ (2) (Section 2.4).

The source states the law of the minimum, not its distribution function: "we propose to model the smallest nominal $P$-value coming from $L$ tests performed in a permutation pass as a beta distributed random variable with shape parameters $k = 1$ and $n = L$" (Section 2.5). It leaves the range of $p$ implicit: its $p$ is a nominal $P$-value, in $[0, 1]$, and the statement above states that range.

The source fits both shapes rather than fixing them: "Instead of fixing the $k$ and $n$ parameters a priori, we use a more flexible approach in which the parameters are estimated by maximum likelihood" (Section 2.5), and it finds "the beta distribution captures well the redundancies between variants, a consequence of LD" (Section 3). The log-likelihood is that of $R$ independent $\mathrm{Beta}(k, n)$ observations.

In the Geuvadis European dataset the source finds that the fitted $n$ values "are consistently smaller than the actual number of variants being tested in cis"; that "the beta distribution is not a good fit for two genes out of the 13 703 tested", by a one-sample Kolmogorov–Smirnov test; that "the smallest adjusted $P$-value estimated using the GEUV_EUR dataset is in the order of $\sim 10^{-128}$"; and that, against an optimal 5% FDR eQTL set from 100 000 permutations, "using 500 permutations with the beta approximation, for example, has the same accuracy to recover the optimal set as the direct method using 1000 permutations" (Section 3).

## Depends on

- [Monte Carlo permutation p-value](../../../../../Probability/hypothesis-testing/permutation-tests/monte-carlo-permutation-pvalue.md)

## Sources

- H. Ongen, A. Buil, A. A. Brown et al., "Fast and efficient QTL mapper for thousands of molecular phenotypes", Bioinformatics 32(10) (2016), 1479–1485 (published online 26 December 2015), Sections 2.2–2.6 (Equations 1–5) and Section 3, <https://doi.org/10.1093/bioinformatics/btv722> (PMC4866519).
