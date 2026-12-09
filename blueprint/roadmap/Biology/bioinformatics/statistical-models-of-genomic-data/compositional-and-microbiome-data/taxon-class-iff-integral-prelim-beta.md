# The classes are centered at the common shift

Let $\mu$ be a probability measure, let
$X$ be a design matrix with $X^{\mathsf T}X$ invertible, suppose there is at least one taxon,
and let the centered log counts follow $y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$
with integrable errors of mean zero. Let $\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ and
let $\beta_j^*$ be the preliminary coefficient estimators. For every taxon $j$ and covariate $k$,
the mean $\mathbb E\beta_{jk}^*$ equals $\delta_k$ exactly for a taxon of class $0$
($\beta_{jk}=0$), is less than $\delta_k$ exactly for class $1$ ($\beta_{jk}<0$), and is greater
than $\delta_k$ exactly for class $2$ ($\beta_{jk}>0$).

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (7) and (13).
