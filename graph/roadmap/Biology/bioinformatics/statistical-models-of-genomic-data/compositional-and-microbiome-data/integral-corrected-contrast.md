# Correcting by the common shift removes the bias

Let $\mu$ be a probability measure,
let $X$ be a design matrix with $X^{\mathsf T}X$ invertible, and let the centered log counts
follow $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ with integrable errors of mean
zero. Let $\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ and let $\beta_j^*$ be the
preliminary coefficient estimator of taxon $j$. For every contrast matrix $A$ and taxon $j$,

$$\mathbb E\bigl[A(\beta_j^*-\delta)\bigr]=A\beta_j,\qquad\text{while}\qquad
\mathbb E\bigl[A\beta_j^*\bigr]=A\beta_j+A\delta.$$

So under a null hypothesis $A\beta_j=A\beta_j^0$ the uncorrected contrast has mean
$A\beta_j^0+A\delta$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, the paragraph after equation (7) and equation (16).
