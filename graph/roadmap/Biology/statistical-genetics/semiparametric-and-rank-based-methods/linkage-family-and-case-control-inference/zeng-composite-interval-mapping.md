# Zeng's composite interval mapping

With multiple QTL, the partial regression of phenotype on a marker interval conditional on markers flanking other intervals depends only on QTL within that interval, so interval mapping with marker cofactors isolates QTL.

Let a backcross or F2 from inbred lines have genotypes that are Markov along each chromosome (no crossover interference), a phenotype $y=\mu+\sum_kb_kq_k+e$ with additive QTL effects $b_k$, no epistasis and independent normal errors $e$ independent of genotypes, and markers $m_j$ in a dense ordered map, with QTL lying strictly between markers.

**Theorem (Zeng, 1994).** Under the hypotheses above the partial regression coefficient of $y$ on marker $m_j$, conditional on all other markers (including the flanking markers $m_{j-1},m_{j+1}$),

$$
b_{y\,m_j\cdot m_{-j}}=\sum_{k:\ q_k\in(m_{j-1},m_{j+1})}b_k\,\lambda_{jk},
$$

depends only on QTL in the two adjacent intervals, with coefficients $\lambda_{jk}$ determined by recombination fractions; conditioning on the flanking markers blocks QTL elsewhere, so composite interval mapping tests in an interval are free of confounding from QTL outside it.

## Depends on

None.

## Proof depends on

- [Interval mapping of quantitative trait loci (Lander–Botstein)](../../../quantitative-genetics/informative-trait-selection-for-multitrait-qtl-mapping/lander-botstein-interval-mapping-of-quantitative-trait-loci.md)
- [Haley–Knott regression with additive and dominance effects](../../../quantitative-genetics/covariance-between-relatives/haley-knott-regression-with-additive-and-dominance-effects.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiple-QTL regression model.
2. Partial regression properties of marker cofactors.
3. Composite interval mapping test.

## Sources

- [Z.-B. Zeng, *Precision mapping of quantitative trait loci*, Genetics 136 (1994), 1457-1468](https://doi.org/10.1093/genetics/136.4.1457)
