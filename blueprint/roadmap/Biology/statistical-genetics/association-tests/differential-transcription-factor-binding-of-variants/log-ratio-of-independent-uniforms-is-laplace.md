# Log-ratio of independent uniforms is Laplace

This page concerns the null distribution of the differential binding score of a single-nucleotide variant under a transcription-factor model. That score is the log-ratio of the binding-score p-values of the reference and the alternative allele. The question is what law it has when the two p-values are independent and uniform.

For a transcription-factor model $M$ of length $m$ and a single-nucleotide variant, let $W$ and $Z$ be the binding-score $p$-values of a length-$m$ subsequence carrying the reference and alternative allele, and let the differential binding score be $D = \log(W/Z)$. Here the binding-score $p$-value of a sequence is the probability, under the distribution of all binding scores of $M$, of a binding score smaller than the one the sequence gets, and $\log$ is the natural logarithm. The Laplace$(0, 1)$ distribution is the law on the real line with density $\tfrac12 e^{-|x|}$, $x \in \mathbb{R}$.

**Theorem.** If $W$ and $Z$ are independent and uniform on $[0, 1]$ (the null hypothesis), then $D$ has the Laplace$(0, 1)$ distribution with density $\tfrac12 e^{-|x|}$.

## Depends on

- [Laplace distribution](../../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)

## Proof depends on

- [Laplace distribution](../../../../Probability/distributions/continuous/laplace-distribution/laplace-measure.md)

## Expansion

$-\log W$ and $-\log Z$ are independent standard exponentials and $D = (-\log Z) - (-\log W)$. The difference of two independent $\mathrm{Exp}(1)$ variables is Laplace$(0, 1)$. In practice the two $p$-values are positively dependent (the sequences differ in one base), so the empirical score is closer to Laplace with a scale $b \ne 1$.

## Sources

- N. Baumgarten, L. Rumpf, T. Kessler and M. H. Schulz, "A statistical approach for identifying single nucleotide variants that affect transcription factor binding", iScience 27 (2024) 109765, <https://doi.org/10.1016/j.isci.2024.109765>, PMCID PMC11088338. STAR Methods, section "Estimating the distribution of differential TF binding scores", Theorem 1.
