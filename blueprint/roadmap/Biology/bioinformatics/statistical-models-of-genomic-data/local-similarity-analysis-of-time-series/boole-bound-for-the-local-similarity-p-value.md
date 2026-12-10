# Boole bound for the local similarity p-value

This page is about the p-value of the local similarity (LSA) score of two time series with a maximal lag. It asks how the tail probability of the absolute LSA score relates to the tail probabilities of the positive and negative partial-sum arrays that the score is computed from.

**Statistic.** Let $X = (X_1,\dots,X_n)$ and $Y = (Y_1,\dots,Y_n)$ be standardized time series, taken as random, and $D \ge 0$ a maximal lag. With $P_{i,0} = P_{0,j} = N_{i,0} = N_{0,j} = 0$, define for $1 \le i,j \le n$ with $|i-j| \le D$

$$P_{i,j} = \max\{0,\ P_{i-1,j-1} + X_i Y_j\}, \qquad N_{i,j} = \max\{0,\ N_{i-1,j-1} - X_i Y_j\},$$

$\hat P = \max_{|i-j|\le D} P_{i,j}$, $\hat N = \max_{|i-j|\le D} N_{i,j}$, and the local similarity score

$$\mathrm{LSA}(X,Y) = \operatorname{sign}(\hat P - \hat N)\,\frac{\max\{\hat P, \hat N\}}{n}.$$

Here $P(\cdot)$ is probability under the joint law of $X$ and $Y$, $x$ is a real number, and a sum over $|i-j|\le D$ runs over the index pairs $1 \le i,j \le n$ with $|i-j| \le D$.

**Theorem.** (Boole bound) For every $x$,
$$P\bigl(|\mathrm{LSA}| > x\bigr) \le \sum_{|i-j|\le D}\Bigl[P\bigl(P_{i,j} > xn\bigr) + P\bigl(N_{i,j} > xn\bigr)\Bigr].$$

## Expansion

The bound uses the inclusion $\{|\mathrm{LSA}| > x\} \subseteq \bigcup_{i,j}\{P_{i,j} > xn\} \cup \bigcup_{i,j}\{N_{i,j} > xn\}$, the unions over $|i-j| \le D$. This inclusion is the definition of $\mathrm{LSA}$ rewritten: $|\mathrm{LSA}| > x$ implies $\max(\hat P,\hat N) > xn$, and $\max(\hat P,\hat N) > xn$ iff some $P_{i,j}$ or $N_{i,j}$ exceeds $xn$. Boole's inequality over the $2[n^2-(n-D-1)(n-D)]$ events gives the bound. The source's Lemma 1 prints the inclusion as an equality. On a tie $\hat P = \hat N > xn$ with $x \ge 0$, $\operatorname{sign}(0) = 0$ gives $\mathrm{LSA} = 0$ while the right-hand side holds, so only the inclusion is true, and it is all the Boole bound uses.

## Sources

- W. E. Durno, N. W. Hanson, K. M. Konwar, S. J. Hallam, "Expanding the boundaries of local similarity analysis", BMC Genomics 14 (Suppl 1) (2013) S3, Theorem 4 (proof), with Lemma 1, <https://doi.org/10.1186/1471-2164-14-S1-S3>, PMCID PMC3549818.
- Q. Ruan, D. Dutta, M. S. Schwalbach, J. A. Steele, J. A. Fuhrman, F. Sun, "Local similarity analysis reveals unique associations among marine bacterioplankton species and environmental factors", Bioinformatics 22 (2006) 2532–2538, <https://doi.org/10.1093/bioinformatics/btl417>.
