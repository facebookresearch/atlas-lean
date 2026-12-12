# Chi-square law of the inverse-variance fixed-effects statistic

Let $k \ge 1$, let
$v_1, \dots, v_k > 0$ be real, and let $X_1, \dots, X_k$ be independent real random variables on a
probability space with $X_i \sim \mathcal N(0, v_i)$. Let $\hat\beta = \sum_i w_i X_i$ with the
inverse-variance weights $w_i = v_i^{-1} / \sum_l v_l^{-1}$, and let
$V = (\sum_i v_i^{-1})^{-1}$. Then $T = \hat\beta^2 / V$ has the chi-square law with one degree
of freedom.

## Sources

- Mägi and Morris (2010), Implementation, "Fixed-effects meta-analysis", which defines $\hat\beta$ with these weights, $V$ and $T$, and says that $T$ "has an approximate $\chi^2$ distribution with one degree of freedom"; the exact law for independent Gaussian estimates with known variances and true effect $0$ is derived here.
