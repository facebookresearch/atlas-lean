# Fixed points of the alternating algorithm

A pair $(\theta^*,\beta^*)$ is a fixed point
when it solves both updates at once:

$$\theta^*=\frac1d\sum_{j=1}^d\bigl(y_j-X\beta_j^*\bigr),\qquad
\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)\quad\text{for every taxon }j.$$

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (4).
