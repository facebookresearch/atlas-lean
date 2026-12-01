# Between-sample changes in taxon ratios are invariant to fixed efficiencies

Suppose two samples $s,t$ on the same nonempty finite taxon set obey the [multiplicative measurement model](multiplicative-measurement.md) with the same positive efficiency vector. Write $a_i^s,a_i^t$ for the positive abundances and $o_i^s,o_i^t$ for the observed proportions. For taxa $i,j$,

$$\frac{o_i^s/o_j^s}{o_i^t/o_j^t}=\frac{a_i^s/a_j^s}{a_i^t/a_j^t}.$$

Within each sample, taking the ratio removes its normalization constant. Both remaining ratios contain the same factor $b_i/b_j$, which cancels between samples. Neither the single ratio $o_i^s/o_j^s$ nor the fold change $o_i^s/o_i^t$ is claimed to be unbiased. For example, if only one efficiency changes between samples, the displayed equality need not hold.

## Depends on

- [Multiplicative measurement of a community composition](multiplicative-measurement.md)

## Proof depends on

- [Multiplicative measurement of a community composition](multiplicative-measurement.md)

## Sources

- M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and correctable bias in metagenomic sequencing experiments,” *eLife* 8 (2019), e46923, Results, equations (3), (6) and (7). [Journal article](https://doi.org/10.7554/eLife.46923).
