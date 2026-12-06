# Multiplicative measurement of a community composition

Let $I$ be a nonempty finite set of taxa. In one sample let $a_i>0$ be the abundance of taxon $i$. For a fixed measurement protocol, let $b_i>0$ be a taxon-specific efficiency that does not depend on the sample. The deterministic observed composition is the [closure](../../../../../Probability/linear-models-multivariate/centred-log-ratio-transform-of-compositional-dat/closure-op.md) of the coordinatewise product:

$$o_i=\frac{a_i b_i}{\sum_{j\in I}a_j b_j}.$$

Thus two proportional efficiency vectors give exactly the same observation. If $p_i=a_i/\sum_j a_j$ is the underlying proportion, the observed-to-underlying proportion ratio is $o_i/p_i=b_i/\sum_j p_j b_j$. Its denominator can differ between samples even when every efficiency stays fixed. The formula describes expected measurement distortion in a deterministic model, not the distribution of finite read counts.

## Expansion

Statement prerequisites:

- [Closure of a positive composition to total one](../../../../../Probability/linear-models-multivariate/centred-log-ratio-transform-of-compositional-dat/closure-op.md)

## Sources

- M. R. McLaren, A. D. Willis and B. J. Callahan, “Consistent and correctable bias in metagenomic sequencing experiments,” *eLife* 8 (2019), e46923, Results, “A mathematical model of MGS bias,” equations (2)–(5). [Journal article](https://doi.org/10.7554/eLife.46923).
