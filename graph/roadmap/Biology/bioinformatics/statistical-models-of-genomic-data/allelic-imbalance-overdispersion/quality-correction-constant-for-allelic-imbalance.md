# Quality correction constant for allelic imbalance

The quality correction constant (QCC) compares observed differences in allelic
imbalance between replicate libraries with differences expected from binomial
sampling. This is the absolute-difference, exact-law version of the estimator.

Take a finite set of genes and $M$ replicates indexed by $0,\ldots,M-1$, with
nonnegative integer maternal and paternal read counts $m_{rg}$ and $p_{rg}$ for
replicate $r$ and gene $g$. Write $C_{rg}=m_{rg}+p_{rg}$ and
$A_{rg}=m_{rg}/C_{rg}$. Throughout, division by zero is defined as zero.
The inputs also
include a real bin base $b$, a common finite set $L$ of real quantile levels,
and, for each pair $r<s$, a finite set $I_{rs}$ of natural-number bin indices
and fitted mixture parameters for each bin. The fit is an input, not part of
the definition.

For each pair and each $i\in I_{rs}$ with $i\ge 1$, set
$\bar C_k=\max(0,\lceil b^k\rceil)$ and
$c_i=\lceil\sqrt{\bar C_{i-1}\bar C_i}\rceil$. Keep genes with positive coverage
in both replicates and mean coverage $(C_{rg}+C_{sg})/2$ in
$(\bar C_{i-1},\bar C_i]$. Skip bins with no such genes and skip index zero.

- The observed law is the empirical distribution of $|A_{rg}-A_{sg}|$ over
  the retained genes, counting each gene once.
- The expected law is that of $|X_1-X_2|/c_i$. Draw a common success probability
  $P$ from a mixture of $\operatorname{Beta}(\alpha_1,\alpha_1)$ and
  $\operatorname{Beta}(\alpha_2,\alpha_2)$ with weights $w$ and $1-w$, where
  $0\le w\le1$, $\alpha_1>1$, and $0<\alpha_2<1$. These parameters are fitted
  for this pair and bin. Given $P$, draw $X_1$ and $X_2$ independently from
  the binomial law with $c_i$ trials and success probability $P$.

For a law with distribution function $F$, use the lower quantile
$\inf\{x:q\le F(x)\}$ when $0<q<1$, and zero otherwise. For each retained bin
and each $q\in L$, form the ratio of the observed to the expected quantile,
omitting zero expected quantiles. The pair's QCC is the arithmetic mean of
those ratios, or zero if none are defined. The QCC for all $M$ replicates is
the arithmetic mean of the pairwise QCCs over all $r<s$, with value zero when
there are fewer than two replicates.

The absolute differences follow the reference implementation; the paper's
Methods describe signed differences. The definition uses the exact expected
law rather than simulated quantiles, and rounds the geometric mean of the
rounded bin boundaries up to a whole read count. The implementation instead
rounds up the geometric mean of the unrounded boundaries.

## Sources

- A. Mendelevich, S. Vinogradova, S. Gupta, A. A. Mironov, S. R. Sunyaev and A. A. Gimelbrant, "Replicate sequencing libraries are important for quantification of allelic imbalance", *Nature Communications* (2021), Methods, Eqs. (3)–(10) and "Quantile analysis and QCC value", <https://doi.org/10.1038/s41467-021-23544-8> (PMC8184992).
- [Qllelic v0.3.2, `ComputeCorrConstantFor2Reps.R`](https://github.com/gimelbrantlab/Qllelic/blob/v0.3.2/R/ComputeCorrConstantFor2Reps.R), sections 2.3–2.4 for the absolute differences.
