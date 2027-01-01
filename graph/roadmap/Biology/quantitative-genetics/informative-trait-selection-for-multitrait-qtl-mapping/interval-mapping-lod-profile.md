# LOD profile for interval mapping in a backcross

Let $X$ be a nonempty finite grid of candidate positions for a single quantitative trait locus (QTL). At each $x\in X$, let $L_x$ be the [backcross interval-mapping likelihood](backcross-interval-likelihood.md) for the same $n\ge 1$ phenotypes $y_i$ and the markers flanking $x$. In the model without a QTL, every phenotype has the same normal density, irrespective of marker genotype.

Let $\varphi_v$ be the centred normal density of variance $v$. Assume the following maxima are attained:

$$L_1^*(x)=\max_{\mu_0,\mu_1\in\mathbb R,\ v>0} L_x(\mu_0,\mu_1,v),\qquad
L_0^*=\max_{\mu\in\mathbb R,\ v>0}\prod_{i=1}^n\varphi_v(y_i-\mu).$$

The **LOD profile** is the function on $X$ given by

$$\operatorname{LOD}(x)=\log_{10}\!\left(\frac{L_1^*(x)}{L_0^*}\right).$$

The null fit is common to every position. The alternative fit allows both genotype means and the common residual variance to vary with the position under test.

## Depends on

- [Backcross interval-mapping likelihood](backcross-interval-likelihood.md)

## Sources

- K. W. Broman and S. Sen, *A Guide to QTL Mapping with R/qtl*, Springer (2009), §4.1, p. 76 (null likelihood) and §4.2.1, pp. 80–83 (maximization and LOD score). DOI 10.1007/978-0-387-92125-9.
