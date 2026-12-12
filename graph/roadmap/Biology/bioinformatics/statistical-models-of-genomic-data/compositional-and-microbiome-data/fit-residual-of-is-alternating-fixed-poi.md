# Residuals at a fixed point

Suppose there is at least one taxon. At every fixed point
$(\theta^*,\beta^*)$ of the alternating algorithm, the residuals of taxon $j$ are

$$y_{ij}-\theta_i^*-\beta_j^{*\mathsf T}x_i=\bigl((I-P)(y_j-\bar y)\bigr)_i,$$

where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_{j'}y_{ij'}$ is the mean over
taxa.
