# Selective genotyping for QTL detection

Genotyping only phenotypic extremes retains most information about a QTL of small effect: the information relative to full genotyping is an explicit function of the selected tail proportion.

Let $N$ individuals have normal phenotypes with a QTL of small additive effect, let only individuals in the upper and lower tails, each of proportion $p\in(0,\tfrac12]$, be genotyped, and let $z_p$ be the upper-$p$ normal quantile.

**Theorem (Darvasi and Soller, 1992).** Under the hypotheses above the information about the QTL effect from selective genotyping, relative to genotyping all $N$, is

$$
\mathrm{RE}(p)=2p\bigl(1+z_p\,i_p\bigr),\qquad i_p=\frac{\varphi(z_p)}{p},
$$

This is the ratio of local (small-effect) Fisher information, equivalently of noncentralities, in the Gaussian model with centred null genotype independent of the residual and known tail cut-offs, for the same number $N$ of phenotyped individuals; it is not an exact power ratio for arbitrary effects or the source's cost-optimal fraction. At total genotyped fraction $2p=\tfrac14$ it is about $0.72$.

## Depends on

None.

## Proof depends on

- [Truncation selection on a standard normal trait](../../../quantitative-genetics/lande-s-selection-gradient/integral-mul-indicator-ioi-div-eq-sqrt.md)
- [Interval mapping of quantitative trait loci (Lander–Botstein)](../../../quantitative-genetics/informative-trait-selection-for-multitrait-qtl-mapping/lander-botstein-interval-mapping-of-quantitative-trait-loci.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tail selection and truncated-normal moments.
2. Expected information on the QTL effect.
3. Relative efficiency and optimal proportion.

## Sources

- [A. Darvasi and M. Soller, *Selective genotyping for determination of linkage between a marker locus and a quantitative trait locus*, Theoretical and Applied Genetics 85 (1992), 353-359](https://doi.org/10.1007/BF00222881)
