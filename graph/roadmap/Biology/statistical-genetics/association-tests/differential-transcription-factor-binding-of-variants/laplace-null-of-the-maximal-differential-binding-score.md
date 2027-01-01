# Laplace null of the maximal differential binding score

For a transcription-factor model $M$ of length $m$ and a single-nucleotide variant, let $W$ and $Z$ be the binding-score $p$-values of a length-$m$ subsequence carrying the reference and alternative allele, and let the differential binding score be $D = \log(W/Z)$.

Let $P$ be a measure on a measurable space. The random variables below are real and measurable up to $P$-null sets. In each case the specified laws make $P$ a probability measure.

1. If $W$ and $Z$ are independent and uniform on $[0, 1]$ (the null hypothesis), then $D$ has the Laplace$(0, 1)$ distribution with density $\tfrac12 e^{-|x|}$. On the null events where either value vanishes, use $w/0 = 0$ and $\log 0 = 0$.
2. Let $n \ge 1$ be an integer and $X_1, \dots, X_n$ be independent Laplace$(0, b)$ variables, $b > 0$, with density $\tfrac{1}{2b}e^{-|x|/b}$. Set $Y = \max_i |X_i|$. Each $|X_i|$ is exponential with rate $1/b$ (mean $b$). For $x \ge 0$, the distribution function and a density of $Y$ are

    $$P(Y \le x) = \bigl(1 - e^{-x/b}\bigr)^n, \qquad f_Y(x) = \frac{n}{b}\,e^{-x/b}\bigl(1 - e^{-x/b}\bigr)^{n-1}.$$

    Here $0^0 = 1$ when $x = 0$ and $n = 1$. The density is zero for $x < 0$. The upper-tail $p$-value for an observed maximum $x \ge 0$ is $P(Y > x) = 1 - (1 - e^{-x/b})^n$.

## Remarks

The source's claims beyond the statement above.

The model uses this law for the maximal absolute differential score $D_{\max}$ over the $n = 2m$ subsequences overlapping the variant on both strands. The scale $b$ is fitted separately for each transcription-factor model, using the Laplace variance $2b^2$ or maximizing $\sum_j \log f_Y(x_j)$ over observed maxima $x_j$. In practice the two $p$-values are positively dependent. A Laplace law with a fitted scale $b \ne 1$ approximates the empirical scores better.

## Sources

- N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, "A statistical approach for identifying single nucleotide variants that affect transcription factor binding", iScience 27 (2024) 109765, <https://doi.org/10.1016/j.isci.2024.109765>, PMCID PMC11088338. STAR Methods: Equation 2, Theorem 1, Equations 3–8, Theorem 2 and Equation 9.
