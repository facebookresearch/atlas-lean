# Mixture copy ratio of a subclonal copy-number event

Let a sequenced sample be a mixture in which a fraction $n \in [0, 1]$ of the DNA comes from non-tumour cells (all diploid) and $1 - n$ from tumour cells. For a clonal event of integer copy number $c$ carried by every tumour cell, the expected number of copies per genome equivalent in the mixture is

$$\mu^{\text{clonal}}(c) = 2n + (1 - n) c.$$

If instead a fraction $s \in [0, 1]$ of the tumour cells do not carry the event and retain two copies, the mixture has three components,

$$\mu^{\text{sub}}(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n) c,$$

so that $\mu^{\text{sub}}(c, 0) = \mu^{\text{clonal}}(c)$; the quantity $1 - s$ is the fraction of tumour cells carrying the event, which the source likens to the tumour cellular prevalence or cancer cell fraction of tissue tumours.

Normalizing by the average copy number of the sample, $2n + (1 - n)\phi$ with $\phi$ the average tumour ploidy, and taking logarithms gives the expected log copy ratio of a bin in copy-number state $c$,

$$\mu_c = \log \frac{2n + 2s(1 - n) + (1 - s)(1 - n) c}{\,2n + (1 - n)\phi\,}.$$

There is a problem of identifiability between clonal and subclonal events, which is especially challenging in ultra-low-pass sequencing and in the absence of allelic information.

## Depends on

- [Average absolute copy number of a tumor sample](../../../tumour-purity-ploidy-and-copy-ratio-algebra/mix-copy.md)

## Expansion

The two displayed means are the expected copy count per genome equivalent under the obvious mixture over cell populations: a sampled DNA fragment comes from a normal cell with probability $n$, from an event-free tumour cell with probability $s(1 - n)$, and from an event-carrying tumour cell with probability $(1 - s)(1 - n)$, contributing $2$, $2$ and $c$ copies respectively. Substituting $s = 0$ recovers the two-component expression, and substituting $s = 1$ gives the diploid value, $\mu^{\text{sub}}(c, 1) = 2$.

The following consequences of the two means are derived here; the source does not state them. Expanding gives

$$\mu^{\text{sub}}(c, s) - 2 = (1 - n)(1 - s)(c - 2),$$

so for fixed $c \ne 2$ and $n < 1$ the map $s \mapsto \mu^{\text{sub}}(c, s)$ is affine and moves strictly monotonically from the clonal value toward the diploid value $2$, and subclonality and low tumour fraction both move the mixture copy number $\mu^{\text{sub}}(c, s)$ monotonically toward $2$. A clonal event in a sample of tumour fraction $(1-n)(1-s)$ and an event of cellular prevalence $1-s$ in a sample of tumour fraction $1-n$ have the same mixture copy number $\mu^{\text{sub}}(c, s)$, so the copy number of a single state cannot separate them. The non-identifiability is visible directly: $\mu^{\text{sub}}(c, s)$ depends on $(n, s)$ only through $2n + 2s(1-n)$ and $(1-s)(1-n)$, and for a single state $c$ the two unknowns enter one equation, so a continuum of pairs reproduces the same ratio, and identifying $(n, s)$ from copy ratios therefore requires either several states observed jointly or additional allelic information.

Fitting the mixture across many bins and several states is what breaks the tie in practice, and ichorCNA does not select solutions in which more than half the genome, or more than 70% of the calls, is subclonal (Methods, "ichorCNA: copy number prediction and tumor fraction estimation", last paragraph).

## Sources

- V. A. Adalsteinsson, G. Ha, S. S. Freeman et al., "Scalable whole-exome sequencing of cell-free DNA reveals high concordance with metastatic tumors", Nature Communications 8 (2017), 1324, Methods ("ichorCNA: copy number prediction and tumor fraction estimation", Eqs. (1) and (2), the emission mean, and the identifiability of clonal and subclonal events in the last paragraph), <https://doi.org/10.1038/s41467-017-00965-y>, PMCID PMC5673918.

The value $\mu^{\text{sub}}(c, 1) = 2$, the direction in which subclonality and low tumour fraction move the mixture copy number, and the identifiability conclusions drawn from the two means are derived in the Expansion, not stated by the source.
