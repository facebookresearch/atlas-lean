# Mixture copy ratio of a subclonal copy-number event

Let a sequenced sample be a mixture in which a fraction $n \in [0, 1]$ of the DNA comes from non-tumour cells (all diploid) and $1 - n$ from tumour cells. For a clonal event of integer copy number $c$ carried by every tumour cell, the expected number of copies per genome equivalent in the mixture is

$$\mu^{\text{clonal}}(c) = 2n + (1 - n) c.$$

If instead a fraction $s \in [0, 1]$ of the tumour cells do not carry the event and retain two copies, the mixture has three components,

$$\mu^{\text{sub}}(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n) c,$$

so that $\mu^{\text{sub}}(c, 0) = \mu^{\text{clonal}}(c)$; the quantity $1 - s$ is the fraction of tumour cells carrying the event, which the source likens to the tumour cellular prevalence or cancer cell fraction of tissue tumours.

Normalizing by the average copy number of the sample, $2n + (1 - n)\phi$ with $\phi$ the average tumour ploidy, and taking logarithms gives the expected log copy ratio of a bin in copy-number state $c$,

$$\mu_c = \log \frac{2n + 2s(1 - n) + (1 - s)(1 - n) c}{\,2n + (1 - n)\phi\,}.$$

## Depends on

- [Average absolute copy number of a tumor sample](../../../tumour-purity-ploidy-and-copy-ratio-algebra/mix-copy.md)

## Remarks

The source's claims beyond the statement above. Adalsteinsson et al. (2017) note that the data may not determine whether an event is clonal or subclonal, above all at ultra-low-pass coverage when no allele frequencies are observed (Methods, "ichorCNA: copy number prediction and tumor fraction estimation", last paragraph); the [Student-t hidden Markov model for tumour fraction](student-t-copy-number-hidden-markov-model.md) states the filter on largely subclonal solutions that ichorCNA applies for this reason.

## Expansion

Further properties of the mixture copy number $\mu^{\text{sub}}(c, s)$ have pages of their own: its [affine form](../../subclonal-mix-copy-eq.md) in $s$, with the diploid value $2$ at $s = 1$, and its [deviation from the diploid value](../../subclonal-mix-copy-sub-two.md); for $n < 1$, subclonality, a larger $s$, [strictly raises it for a loss](../../strict-mono-subclonal-mix-copy.md) ($c < 2$) and [strictly lowers it for a gain](../../strict-anti-subclonal-mix-copy.md) ($c > 2$), and for $s < 1$ a lower tumour fraction, a larger $n$, moves it strictly the same way, [for a loss](../../strict-mono-subclonal-mix-copy-non-tumou.md) and [for a gain](../../strict-anti-subclonal-mix-copy-non-tumou.md); and an event carried by a fraction $1 - s$ of the tumour cells, in a sample of tumour fraction $1 - n$, has the [same mixture copy number as a clonal event](../../subclonal-mix-copy-eq-mix-copy.md) in a sample of tumour fraction $(1 - n)(1 - s)$.

## Sources

- V. A. Adalsteinsson, G. Ha, S. S. Freeman et al., "Scalable whole-exome sequencing of cell-free DNA reveals high concordance with metastatic tumors", Nature Communications 8 (2017), 1324, Methods ("ichorCNA: copy number prediction and tumor fraction estimation", Eqs. (1) and (2), the emission mean, and the identifiability of clonal and subclonal events in the last paragraph), <https://doi.org/10.1038/s41467-017-00965-y>, PMCID PMC5673918.
