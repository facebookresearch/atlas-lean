# Purity-adjusted heterogeneity index for multi-region sequencing

Let $g \ge 1$ mutated genes be sequenced in $b \ge 2$ samples of one tumour. In sample $j$, gene $i$
has $x_{ij}$ variant reads out of coverage $n_{ij} > 0$, with $x_{ij} \le n_{ij}$, and every sample has
at least one gene with $x_{ij} > 0$. The observed variant allele frequency is
$\widehat{\mathrm{VAF}}_{ij} = x_{ij}/n_{ij}$, and the one-sided upper 95% confidence limit is the
exact Clopper–Pearson limit

$$\mathrm{CI}_{ij} = \max\{\, v \in [0,1] : F(x_{ij};\, n_{ij}, v) \ge 0.05 \,\},$$

where $F(\cdot\,; n, v)$ is the binomial distribution function. The tumour cell fraction of sample $j$
is estimated by the mean allele frequency $T_j = \frac1g \sum_i \widehat{\mathrm{VAF}}_{ij}$, which is
positive. The purity-adjusted distance of gene $i$ between samples $j$ and $k$ is

$$D_{ijk} = \min\!\left( \left|\frac{\widehat{\mathrm{VAF}}_{ij}}{T_j} - \frac{\widehat{\mathrm{VAF}}_{ik}}{T_k}\right|,\
\left|\frac{\mathrm{CI}_{ij}}{T_j} - \frac{\widehat{\mathrm{VAF}}_{ik}}{T_k}\right|,\
\left|\frac{\widehat{\mathrm{VAF}}_{ij}}{T_j} - \frac{\mathrm{CI}_{ik}}{T_k}\right| \right),$$

and the **heterogeneity index** is the mean over genes and unordered sample pairs,

$$\mathrm{HET} = \frac{\sum_{i}\sum_{j}\sum_{k<j} D_{ijk}}{g\, b(b-1)/2}.$$

## Sources

- L. R. Yates, M. Gerstung, S. Knappskog, C. Desmedt, G. Gundem, P. Van Loo, T. Aas,
  L. B. Alexandrov, D. Larsimont, H. Davies, et al., "Subclonal diversification of primary breast
  cancer revealed by multiregion sequencing", Nature Medicine 21 (2015) 751-759, Online Methods,
  "Measuring heterogeneity in targeted capture data", parts (i)-(iii),
  <https://doi.org/10.1038/nm.3886> (PMC4500826).
