# Regression Loss

Centered residual sum of squares of the regression of the phenotype values on the component
scores over a set $R$ of target-validation individuals. For weights $\alpha_j$ it is
$\sum_{i \in R} \bigl((y_i - \bar y_R) - \sum_j \alpha_j (x_{ij} - \bar x_{jR})\bigr)^2$, where
$y_i$ is the phenotype value of individual $i$, $x_{ij}$ its $j$-th component score, and
$\bar y_R$ and $\bar x_{jR}$ are the means over $R$.
