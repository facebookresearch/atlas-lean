# Law of the maximum of absolute Laplace variables

This page concerns the largest absolute value among several independent Laplace variables. It also covers how that law serves as the null model for the maximal differential binding score of a single-nucleotide variant under a transcription-factor model, and how its scale is fitted and a $p$-value computed.

For a transcription-factor model $M$ of length $m$ and a single-nucleotide variant, let $W$ and $Z$ be the binding-score $p$-values of a length-$m$ subsequence carrying the reference and alternative allele, and let the differential binding score be $D = \log(W/Z)$. Here the binding-score $p$-value of a sequence is the probability, under the distribution of all binding scores of $M$, of a binding score smaller than the one the sequence gets, and $\log$ is the natural logarithm. The variant is overlapped by $m$ subsequences of length $m$ on each strand, so $n = 2m$ subsequences in all. Each gives a differential score $D$, and the maximal differential score $D_{\max}$ of the variant is the largest absolute value of these $n$ scores.

The number $n \ge 1$ is a count of variables, and $b > 0$ is a scale. For each index $i = 1, \dots, n$, $X_i$ denotes a real random variable. So $X_1, \dots, X_n$ are $n$ such variables, the last of them being $X_n$. The Laplace$(0, b)$ distribution is the law on the real line with density $\tfrac{1}{2b}e^{-|x|/b}$, $x \in \mathbb{R}$. $Y$ is the largest of $|X_1|, \dots, |X_n|$. $P(Y \le x)$ is its distribution function and $f_Y$ is its density. $\operatorname{Var}$ is the variance of the observed differential scores $D$ of the model $M$ over a set of variants. The observed maxima $x_j$ are the values of $D_{\max}$ observed for $M$ over a set of variants, indexed by $j$.

**Theorem.** Let $X_1, \dots, X_n$ be independent Laplace$(0, b)$ variables, $b > 0$, with density $\tfrac{1}{2b}e^{-|x|/b}$, and $Y = \max_i |X_i|$. Then $|X_i|$ is exponential with mean $b$, and
$$P(Y \le x) = \bigl(1 - e^{-x/b}\bigr)^n, \qquad f_Y(x) = \frac{n}{b}\,e^{-x/b}\bigl(1 - e^{-x/b}\bigr)^{n-1}, \qquad x \ge 0.$$
The maximal differential score $D_{\max}$ over the $n = 2m$ subsequences overlapping the variant on both strands is modelled by this law, with $b$ fitted per transcription-factor model (by the moment relation $\operatorname{Var} = 2b^2$, or by maximizing $\sum_j \log f_Y(x_j)$ over observed maxima $x_j$), and the $p$-value of an observed maximum $x$ is $1 - (1 - e^{-x/b})^n$.

## Depends on

- [Laplace distribution](../../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)

## Proof depends on

- [Laplace distribution](../../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)

## Expansion

Folding the Laplace density at zero gives the exponential law of $|X_i|$. The CDF of a maximum of independent variables is the product of their CDFs. In practice the overlapping windows are not independent, and the fitted $b$ absorbs part of this.

## Sources

- N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, "A statistical approach for identifying single nucleotide variants that affect transcription factor binding", iScience 27 (2024) 109765, <https://doi.org/10.1016/j.isci.2024.109765>, PMCID PMC11088338. STAR Methods, section "Derivation of the distribution of the maximal differential TF binding scores", Theorem 2.
