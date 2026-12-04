# Log-linear economy with a zero lower bound

The output gap $x_t$, the inflation rate $\pi_t = p_t - p_{t-1}$ (with $p_t$ the log price level) and the short nominal interest rate $i_t$ satisfy, in
each period,

$$x_t = \mathbb{E}_tx_{t+1} - \sigma\bigl(i_t - \mathbb{E}_t\pi_{t+1} - r^n_t\bigr),\qquad \pi_t = \kappa x_t + \beta\,\mathbb{E}_t\pi_{t+1} + u_t,\qquad i_t \ge 0,$$

with $\sigma, \kappa > 0$ and $0 < \beta < 1$. Here $r^n_t$ is the natural rate of interest, an exogenous process, and $u_t$ is a cost-push disturbance. The
first equation is the IS relation and the second the aggregate-supply (New Keynesian Phillips) relation. The steady-state natural rate is
$\bar r = \beta^{-1} - 1 > 0$. Policy is evaluated by the loss

$$\mathbb{E}_0\sum_{t\ge0}\beta^t\bigl(\pi_t^2 + \lambda x_t^2\bigr),\qquad \lambda > 0 .$$

The source obtains these relations as a log-linear approximation of the economy of
[New Keynesian economy with money and policy rules](../irrelevance-of-quantitative-easing-at-the-zero-bound/new-keynesian-economy-with-money-and-policy-rules.md)
around its zero-inflation steady state, and the loss as a second-order approximation of household utility. Both approximations are taken from
the source as given.

## Depends on

- [New Keynesian economy with money and policy rules](../irrelevance-of-quantitative-easing-at-the-zero-bound/new-keynesian-economy-with-money-and-policy-rules.md)

## Sources

- G. B. Eggertsson and M. Woodford, "The zero bound on interest rates and optimal monetary policy", *Brookings Papers on Economic Activity* 2003(1):139–233, <https://doi.org/10.1353/eca.2003.0010>, equations (23)–(25) and (28) with footnotes 33–40 (printed pp.167–169, 174).
