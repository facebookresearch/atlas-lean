# Centered coefficients

For a design matrix $X$ with rows $x_i$ over the $n$ samples, an
index $k_0$ (the intercept column in the model) and coefficients $b_j$, the centered coefficients
are

$$\beta_j=b_j-\Bigl(\frac1n\sum_{i=1}^n x_i^{\mathsf T}b_j\Bigr)\,e_{k_0},$$

where $e_{k_0}$ is the standard basis vector of index $k_0$ (an empty mean is $0$).
