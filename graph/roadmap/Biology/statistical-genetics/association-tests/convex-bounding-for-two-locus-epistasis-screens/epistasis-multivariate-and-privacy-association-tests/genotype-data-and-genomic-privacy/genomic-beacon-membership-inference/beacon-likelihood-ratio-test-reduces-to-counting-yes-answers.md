# Beacon likelihood-ratio test reduces to counting yes answers

A genomic beacon over $N$ genomes answers queries "is allele $A$ present at position $y$ of chromosome $z$?" with yes ($x = 1$) or no ($x = 0$). An adversary holding a target genome queries $n$ sites at which the target carries the alternate allele and records $x_1,\dots,x_n$. Let $D_N$ be the probability that none of $N$ genomes carries the alternate allele at a queried site (under the allele-frequency distribution of the population; $D_{N-1}$ is $D_0$ when $N = 0$) and $\delta$ the probability that the target's allele is missing from the beacon copy through a sequencing or calling error. Assume the answers are independent across sites, with

$$H_0 \ (\text{target not in beacon}): \Pr(x_i = 0) = D_N, \qquad H_1 \ (\text{target in beacon}): \Pr(x_i = 0) = \delta D_{N-1}.$$

Let $\Lambda$ be the log-likelihood ratio of $H_0$ to $H_1$ for the answers $x_1,\dots,x_n$, and $S_n = \sum_i x_i$ the yes count.

1. If $0 < D_N < 1$ and $0 < \delta D_{N-1} < 1$, then for every sequence of answers in $\{0, 1\}$ the log-likelihood ratio is affine in the number of yes answers,

   $$\Lambda = \sum_{i=1}^n \Bigl[x_i \log\frac{1-D_N}{1-\delta D_{N-1}} + (1-x_i)\log\frac{D_N}{\delta D_{N-1}}\Bigr] = nB + C\sum_{i=1}^n x_i,$$

   with $B = \log\bigl(D_N/(\delta D_{N-1})\bigr)$ and $C = \log\bigl(\delta D_{N-1}(1-D_N)/(D_N(1-\delta D_{N-1}))\bigr)$. The sign of $C$ is the sign of $\delta D_{N-1} - D_N$. If moreover $\delta D_{N-1} < D_N$, then $C < 0$, and $\Lambda < t$ holds exactly when $\sum_i x_i > (t - nB)/C$.
2. Under $H_0$, the yes count $S_n$ is $\mathrm{Binomial}(n, 1-D_N)$.
3. For $0 < \alpha < 1$, let $t'_n = \inf\{t : \Pr_{H_0}(S_n \le t) \ge 1 - \alpha\}$ be the lower $(1-\alpha)$-quantile of $S_n$ under $H_0$ and $z_{1-\alpha}$ the standard normal $(1-\alpha)$-quantile. Then $\Pr_{H_0}(S_n > t'_n) \le \alpha$, and $\Pr_{H_0}(S_n > t) > \alpha$ for every $t < t'_n$. If moreover $0 < D_N < 1$, then $(t'_n - n(1-D_N))/\sqrt{n D_N(1-D_N)} \to z_{1-\alpha}$, and the normal threshold $n(1-D_N) + z_{1-\alpha}\sqrt{n D_N(1-D_N)}$ has rejection probability $\Pr_{H_0}\bigl(S_n > n(1-D_N) + z_{1-\alpha}\sqrt{n D_N(1-D_N)}\bigr) \to \alpha$.
4. $1.64 < z_{0.95} < 1.65$.

## Remarks

The source's claims beyond the statement above.

- For $\alpha = 0.05$ the source computes the threshold as "$t'_\alpha = n(1.65\sigma_0 + \theta_0)$" (Aziz et al., Methods, "Risk analysis of a beacon service", the display after Eq. (6)).
- "This analysis allows the beacon service providers and data owners to calculate the risk involved while sharing their beacon data." (Methods, introduction)
- "Given N samples and n number of queries, this analysis will help us to determine the number of correct answers that can be returned without identifying the victim." (Methods, "Risk analysis of a beacon service")

## Sources

- M. M. A. Aziz, R. Ghasemi, M. Waliullah and N. Mohammed, "Aftermath of Bustamante attack on genomic beacon service", BMC Medical Genomics 10 (Suppl. 2) (2017), <https://doi.org/10.1186/s12920-017-0278-x>, PMCID PMC5547468. Eqs. (1)–(4) and (6), restating the attack of Shringarpure and Bustamante, Am. J. Hum. Genet. 97 (2015), <https://doi.org/10.1016/j.ajhg.2015.09.010>.
