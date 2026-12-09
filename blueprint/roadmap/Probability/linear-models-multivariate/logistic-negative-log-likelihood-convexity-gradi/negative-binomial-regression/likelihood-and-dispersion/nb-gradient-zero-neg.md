# No root of the negative binomial score equation for all-zero counts

For a shape
$\theta > 0$, a real design matrix $X$ with finitely many rows and columns, offset $o$, responses
$y$ and $\eta(\beta) = X\beta + o$, let $s_i = \theta(y_i - e^{\eta_i})/(\theta + e^{\eta_i})$. If
every count is $0$ and some column $j$ of $X$ has nonnegative entries, not all zero (an intercept,
say), then component $j$ of the score vector $X^\top s(\beta)$, namely $\sum_i X_{ij}s_i(\beta)$, is
negative at every $\beta$.
