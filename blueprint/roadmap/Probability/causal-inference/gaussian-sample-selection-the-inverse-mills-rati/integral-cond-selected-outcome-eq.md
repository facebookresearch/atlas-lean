# Selected-sample mean under Gaussian selection

Let $u$ and $\eta$ be independent standard normal random variables on a probability space, with $u$ measurable, and let the outcome be $m + \sigma_{12}u + \sqrt{\sigma_{11} - \sigma_{12}^2}\,\eta$. Conditional on selection $\{u \ge -c\}$, its mean is

$$m + \sigma_{12}\,\lambda(c), \qquad \lambda(c) = \frac{\varphi(c)}{\Phi(c)},$$

where $\varphi$ and $\Phi$ are the standard normal density and distribution function (Heckman's selection equation).

The identity needs no restriction on $\sigma_{11}$ and $\sigma_{12}$. When $\sigma_{11} < \sigma_{12}^2$ the square root is taken to be $0$, so for instance $(\sigma_{11}, \sigma_{12}) = (0, 1)$ gives the outcome $m + u$. For all $\sigma_{11}, \sigma_{12}$, $\sigma_{12}$ is the covariance of the outcome error with $u$; $\sigma_{11}$ is its variance exactly when $\sigma_{11} \ge \sigma_{12}^2$ (otherwise the variance is $\sigma_{12}^2$).
