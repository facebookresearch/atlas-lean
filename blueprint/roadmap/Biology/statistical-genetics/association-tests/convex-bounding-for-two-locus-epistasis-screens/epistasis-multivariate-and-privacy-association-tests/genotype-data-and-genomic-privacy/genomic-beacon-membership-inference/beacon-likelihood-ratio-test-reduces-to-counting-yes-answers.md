# Beacon likelihood-ratio test reduces to counting yes answers

A genomic beacon over $N$ genomes answers queries "is allele $A$ present at position $y$ of chromosome $z$?" with yes ($x = 1$) or no ($x = 0$). An adversary holding a target genome queries $n$ sites at which the target carries the alternate allele and records $x_1,\dots,x_n$. Let $D_N$ be the probability that none of $N$ genomes carries the alternate allele at a queried site (under the allele-frequency distribution of the population) and $\delta$ the probability that the target's allele is missing from the beacon copy through a sequencing or calling error. Assume the answers are independent across sites, with $0 < D_N < 1$, $0 < \delta D_{N-1} < 1$ and

$$H_0 \ (\text{target not in beacon}): \Pr(x_i = 0) = D_N, \qquad H_1 \ (\text{target in beacon}): \Pr(x_i = 0) = \delta D_{N-1}.$$

Then, for every sequence of answers in $\{0, 1\}$, the log-likelihood ratio is affine in the number of yes answers,

$$\Lambda = \sum_{i=1}^n \Bigl[x_i \log\frac{1-D_N}{1-\delta D_{N-1}} + (1-x_i)\log\frac{D_N}{\delta D_{N-1}}\Bigr] = nB + C\sum_{i=1}^n x_i,$$

with $B = \log\bigl(D_N/(\delta D_{N-1})\bigr)$ and $C = \log\bigl(\delta D_{N-1}(1-D_N)/(D_N(1-\delta D_{N-1}))\bigr)$. Moreover:

1. If $\delta D_{N-1} < D_N$, then $C < 0$, and $\Lambda < t$ holds exactly when $\sum_i x_i > (t - nB)/C$.
2. Under $H_0$, the yes count $S_n = \sum_i x_i$ is $\mathrm{Binomial}(n, 1-D_N)$, and $(S_n - n(1-D_N))/\sqrt{n D_N(1-D_N)}$ converges in distribution to the standard normal law.
3. For $0 < \alpha < 1$, let $t'_n$ be the $(1-\alpha)$-quantile of $S_n$ under $H_0$ and $z_{1-\alpha}$ the standard normal $(1-\alpha)$-quantile. Then $\Pr_{H_0}(S_n > t'_n) \le \alpha$, and $\Pr_{H_0}(S_n > t) > \alpha$ for every $t < t'_n$. Moreover $(t'_n - n(1-D_N))/\sqrt{n D_N(1-D_N)} \to z_{1-\alpha}$, and the normal threshold $n(1-D_N) + z_{1-\alpha}\sqrt{n D_N(1-D_N)}$ has rejection probability $\Pr_{H_0}\bigl(S_n > n(1-D_N) + z_{1-\alpha}\sqrt{n D_N(1-D_N)}\bigr) \to \alpha$.
4. $1.64 < z_{0.95} < 1.65$.

## Remarks

The source's level-$\alpha$ threshold is the normal threshold of item 3, which it writes $t'_\alpha \approx n(1-D_N) + z_{1-\alpha}\sqrt{n D_N(1-D_N)}$; item 3's $t'_n$ is the exact threshold. A data owner can evaluate it from $N$ and the site-frequency distribution to see how many correct yes answers a beacon can return before membership becomes detectable.

## Expansion

Expand the two Bernoulli log-likelihoods and collect the coefficient of $x_i$. The sign of $C$ is the sign of $\delta D_{N-1}(1-D_N) - D_N(1-\delta D_{N-1}) = \delta D_{N-1} - D_N$, so under the natural condition that a member's "no" answers are rarer than a non-member's, more yes answers mean stronger evidence of membership, and the test needs only the count. The threshold is the upper $\alpha$ quantile of the binomial count, approximated by the central limit theorem.

Statement prerequisites:

Its statement uses only the notions recalled above.

Proof prerequisites:

- [De Moivre–Laplace limit theorem, convergence in distribution](../../../../../../../Probability/central-limit-theorems/de-moivre-laplace-theorem/de-moivre-laplace-tendsto-in-distributio.md)

## Sources

- M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), <https://doi.org/10.1186/s12920-017-0278-x>, PMCID PMC5547468. Eqs. (1)–(4) and (6), restating the attack of Shringarpure and Bustamante, Am. J. Hum. Genet. 97 (2015), <https://doi.org/10.1016/j.ajhg.2015.09.010>.
