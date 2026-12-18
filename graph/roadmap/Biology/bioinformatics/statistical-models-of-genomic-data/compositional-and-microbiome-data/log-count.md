# Log observed count model

For samples $i$ with covariate rows $x_i$ (the rows of the
design matrix $X$), taxa $j$, log sampling fractions $s_i$, log sequencing efficiencies $c_j$,
log fold changes $b_j$ of the absolute abundance and errors $e_{ij}$, the log observed count is

$$o_{ij}=s_i+c_j+b_j^{\mathsf T}x_i+e_{ij}.$$

The definition is the formula only: it imposes none of the source's conditions on the errors
(mean $\mathbb E(e_{ij})=0$, variance $\operatorname{Var}(e_{ij})=\sigma^2_{ij}$, independence
across samples).

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Assumptions 1–3 and equation (1).
