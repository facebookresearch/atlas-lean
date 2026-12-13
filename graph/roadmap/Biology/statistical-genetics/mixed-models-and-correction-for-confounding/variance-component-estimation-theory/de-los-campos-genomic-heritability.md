# Genomic heritability versus trait heritability

Genomic heritability, the variance explained by the best linear marker predictor of genetic value, never exceeds trait heritability, with equality exactly when the genetic value is a linear function of the markers.

Let $y=g+e$ where $g$ is the additive genetic value and $e$ the non-additive and environmental remainder, with $\operatorname{Var}(y)>0$, $g,e$ square integrable, $\operatorname{Cov}(g,e)=0$, and let $X$ be a vector of marker genotypes with positive definite covariance and $\operatorname{Cov}(e,X)=0$; let $h^2=\operatorname{Var}(g)/\operatorname{Var}(y)$ and let $\hat g=\operatorname{Cov}(g,X)\operatorname{Var}(X)^{-1}(X-\mathbb{E}X)$ be the linear projection of $g$ on the markers.

**Theorem (de los Campos, Sorensen and Gianola, 2015).** Under the hypotheses above

$$
h_g^2:=\frac{\operatorname{Var}(\hat g)}{\operatorname{Var}(y)}=h^2-\frac{\operatorname{Var}(g-\hat g)}{\operatorname{Var}(y)}\le h^2,
$$

Since $\operatorname{Cov}(e,X)=0$, the projection of $y$ on the markers equals $\hat g$, so $h_g^2$ is the variance explained by regressing $y$ on the markers. Equality holds if and only if $g$ is almost surely an affine function of $X$, and the gap $\operatorname{Var}(g-\hat g)/\operatorname{Var}(y)$ is the additive variance not tagged linearly by the markers.

## Depends on

None.

## Proof depends on

- [Total-variance decomposition](../../../../Probability/moments/finite-conditioning-cells-tower-property-and-tot/sum-mul-sq-sub-eq-within-add-between.md)
- [Residual as projection onto the orthogonal complement](../principal-component-correction-for-stratificatio/adjusted-eq-star-projection-orthogonal.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Genetic value and marker-based linear projection.
2. Variance decomposition and inequality.
3. Equality condition and missing heritability.

## Sources

- [G. de los Campos, D. Sorensen and D. Gianola, *Genomic heritability: what is it?*, PLoS Genetics 11 (2015), e1005048](https://doi.org/10.1371/journal.pgen.1005048)
