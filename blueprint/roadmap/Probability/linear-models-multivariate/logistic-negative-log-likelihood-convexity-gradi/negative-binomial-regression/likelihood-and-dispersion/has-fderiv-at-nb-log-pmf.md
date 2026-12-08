# Joint score of a negative binomial count

For $\theta > 0$, a count $y$ and every $\eta$,
the function
$\sum_{j\lt y}\log(\theta+j) - \log y! + \theta\log\theta + y\eta - (y+\theta)\log(\theta+e^\eta)$ of
$(\theta, \eta)$ (for $\theta > 0$ the negative binomial log mass function at $y$ with shape
$\theta$ and mean $e^\eta$; see `log_negBinomialReal_exp_eq_nbLogPmf`) is differentiable with
partial derivatives the shape score
$\sum_{j\lt y}\frac1{\theta+j} + \log\theta + 1 - \log(\theta+\mu) - \frac{y+\theta}{\theta+\mu}$ and
the score $\theta(y - \mu)/(\theta + \mu)$, with $\mu = e^\eta$.
