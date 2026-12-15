# Centering removes the taxon effects

Suppose column $k_0$ of the design matrix $X$ is the
intercept, $x_{ik_0}=1$ for every sample $i$. Then the centered log counts
$y_{ij}=o_{ij}-\bar o_{\cdot j}$ of the model $o_{ij}=s_i+c_j+b_j^{\mathsf T}x_i+e_{ij}$ satisfy

$$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij},\qquad\theta_i=s_i-\bar s,\qquad
\epsilon_{ij}=e_{ij}-\bar e_{\cdot j},$$

where $\bar o_{\cdot j}$, $\bar s$ and $\bar e_{\cdot j}$ are means over the $n$ samples (a vector
centered over samples has entries $v_i-\bar v$, `meanCenter_apply`) and
$\beta_j=b_j-\bigl(n^{-1}\sum_ix_i^{\mathsf T}b_j\bigr)e_{k_0}$ are the centered coefficients, so
$\beta_{jk}=b_{jk}$ for $k\ne k_0$ (`centeredCoef_of_ne`). The log efficiencies $c_j$ cancel.
This is a pointwise identity; it needs no probability law.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (3).
