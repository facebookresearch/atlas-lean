# Sample RSquared

Centered sample squared correlation of a phenotype $y_1, \dots, y_n$ with predictions
$z_1, \dots, z_n$. With sample means $\bar y$ and $\bar z$, $S_{yy} = \sum_i (y_i - \bar y)^2$,
$S_{zz} = \sum_i (z_i - \bar z)^2$ and $S_{yz} = \sum_i (y_i - \bar y)(z_i - \bar z)$, the value
is `none` when $n = 0$ or $S_{yy} = 0$; otherwise it is $0$ when $S_{zz} = 0$ (constant
predictions) and $S_{yz}^2 / (S_{yy} S_{zz})$ when $S_{zz} \ne 0$.
