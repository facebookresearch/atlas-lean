# Fixation index of equally weighted subpopulations

For $K$ subpopulations, a set of
alleles, finite or infinite, and real numbers $p_{k,i}$, the frequency of allele $i$ in
subpopulation $k$, let
$H_S = 1 - \frac1K \sum_k \sum_i p_{k,i}^2$ and $H_T = 1 - \sum_i \bar p_i^2$ with
$\bar p_i = \frac1K \sum_k p_{k,i}$. The fixation index is

$$
F_{ST} = \frac{H_T - H_S}{H_T}
  = \frac{\frac{1}{K}\sum_{k=1}^{K}\sum_{i} p_{k,i}^2
      - \sum_{i}\big(\sum_{k=1}^{K} \frac{p_{k,i}}{K}\big)^2}
    {1 - \sum_{i}\big(\sum_{k=1}^{K} \frac{p_{k,i}}{K}\big)^2},
$$

where the sums over alleles are series, a sum of a family that is not summable is read as $0$,
the ratio is read as $0$ when $H_T = 0$, and $\frac1K$ is read as $0$ when $K = 0$. When the
frequencies of each subpopulation are nonnegative and sum to $1$, $H_S$ and $H_T$ are called the
mean within-subpopulation and the total heterozygosity.

The source's version: Alcala and Rosenberg define $F_{ST}$ by Equations (1.1) and (2.1) for
$K \ge 2$ equally weighted subpopulations and allele frequencies in $[0, 1]$ summing to $1$ in each
subpopulation, at a polymorphic locus, so that $H_T > 0$.

## Sources

- N. Alcala and N. A. Rosenberg, *Mathematical constraints on $F_{ST}$: multiallelic markers in arbitrarily many populations*, Phil. Trans. R. Soc. B 377 (2022) 20200414 (the published version, read on PubMed Central, PMC9014193), Equation (1.1) in Section 1, and Equation (2.1) and the setting of the source's version in Section 2.
