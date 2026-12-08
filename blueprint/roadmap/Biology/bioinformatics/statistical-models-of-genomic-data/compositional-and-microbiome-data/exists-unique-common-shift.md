# A single shift for every taxon

Let $\mu$ be a probability measure on outcomes $\omega$,
let $X$ be a design matrix with $X^{\mathsf T}X$ invertible, and suppose there is at least one
taxon. Suppose the centered log counts follow
$y_{ij}(\omega)=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}(\omega)$, where every error
$\epsilon_{ij}$ is integrable with $\mathbb E\epsilon_{ij}=0$, and let
$(\theta^*(\omega),\beta^*(\omega))$ be, for almost every outcome, a fixed point of the
alternating algorithm, with integrable components $\theta_i^*$. Then there is exactly one vector
$\delta$ of covariate coefficients with

$$\mathbb E\theta^*=\theta-X\delta\qquad\text{and}\qquad
\mathbb E\beta_j^*=\beta_j+\delta\quad\text{for every taxon }j.$$

The shift $\delta$ does not depend on the taxon.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (6) and (7).
