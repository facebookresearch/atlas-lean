# Composite inflation with staggered wages and prices

In the [New Keynesian economy with a nonproduced input](new-keynesian-economy-with-a-nonproduced-input.md), replace the wage-setting condition by
staggered nominal wages and prices with constant desired markups $\mu_w$ and $\mu_p$. Suppose wage and price inflation satisfy

$$\pi^w = \beta\mathbb{E}\pi^w_{+1} - \lambda_w(w - mrs - \mu_w),\qquad \pi^p = \beta\mathbb{E}\pi^p_{+1} + \lambda_p(mc + \mu_p),\qquad \lambda_w, \lambda_p > 0 .$$

Let $y_2$, $w_2$ be output and the real wage under flexible wages and prices, where $w_2 = mrs_2 + \mu_w$ and $mc_2 = -\mu_p$, and let $y_1$ be first-best output.
Let $\pi = (\lambda_w\pi^p + \lambda_p\pi^w)/(\lambda_w + \lambda_p)$ and $\mu = \mu_p + \mu_w$. Then

$$\pi = \beta\mathbb{E}\pi_{+1} + \kappa(y - y_1 + \delta),\qquad \kappa = \frac{\lambda_w\lambda_p(1+\varphi)}{(\lambda_w + \lambda_p)(1-\alpha)},\qquad \delta = y_1 - y_2 = \frac{\mu(1-\alpha)}{1+\varphi} .$$

So keeping output at a constant distance from first best is equivalent to keeping the composite inflation rate constant.

*Proof.*

*Gaps in $mrs$ and $mc$.* With $y = \alpha m + (1-\alpha)n$ and the same $m$, $\xi$, $mrs = \alpha m + (1 - \alpha + \varphi)n + \xi$ gives

$$mrs - mrs_2 = \Bigl(1 + \frac{\varphi}{1-\alpha}\Bigr)(y - y_2).$$

Also $mc = w - \log(1-\alpha) - \alpha(m - n)$ gives $mc + \mu_p = (w - w_2) + \frac{\alpha}{1-\alpha}(y - y_2)$.

*Inflation equations.*

$$\pi^w = \beta\mathbb{E}\pi^w_{+1} - \lambda_w(w - w_2) + \lambda_w\Bigl(1 + \frac{\varphi}{1-\alpha}\Bigr)(y - y_2),\qquad \pi^p = \beta\mathbb{E}\pi^p_{+1} + \lambda_p(w - w_2) + \frac{\lambda_p\alpha}{1-\alpha}(y - y_2) .$$

In the weighted average with weights $\lambda_w$ on $\pi^p$ and $\lambda_p$ on $\pi^w$ the real-wage terms cancel, leaving the coefficient
$\lambda_w\lambda_p(1+\varphi)/((1-\alpha)(\lambda_w + \lambda_p))$ on $y - y_2$.

*Distance between first and second best.* At first best $mrs_1 = mpn_1$, while under flexible wages and prices
$mrs_2 + \mu_w = w_2 = mpn_2 - \mu_p$. Since $mrs - mpn = (1+\varphi)n + \xi - \log(1-\alpha)$, this gives $n_1 - n_2 = \mu/(1+\varphi)$, hence $\delta$. $\square$

The source states this as its equation (26), for the Erceg–Henderson–Levin model, with the inflation equations taken from that model; they are
taken from the source as given. The source's remarks on optimal policy in that model are not stated here. The proof is this page's own.

## Depends on

- [New Keynesian economy with a nonproduced input](new-keynesian-economy-with-a-nonproduced-input.md)

## Proof depends on

None.

## Sources

- O. Blanchard and J. Galí, "Real wage rigidities and the New Keynesian model", *Journal of Money, Credit and Banking* 39(s1):35–65, 2007, <https://doi.org/10.1111/j.1538-4616.2007.00015.x>, Section 5.2, equation (26).
