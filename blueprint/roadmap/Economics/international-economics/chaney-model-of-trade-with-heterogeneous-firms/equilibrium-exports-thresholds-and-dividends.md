# Equilibrium exports, thresholds and dividends in Chaney's model

In [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md), normalize the mass of potential entrants of each sector in country $k$ to $w_kL_k$. An *equilibrium* is a dividend per share $\pi \ge 0$, with incomes $Y_k = (1 + \pi)w_kL_k$ and world output $Y = \sum_k Y_k$, together with, for every sector $h$ and destination $j$, a [price index consistent with selection](equilibrium-price-index.md) $P^h_j$, such that the dividend equals world profits per share:

$$\pi = \frac{\sum_{h=1}^{H}\sum_{k,l=1}^{N}w_kL_k\int_{\bar\varphi^h_{kl}}^{\infty}\pi^h_{kl}(\varphi)\,dG_h(\varphi)}{\sum_{n=1}^{N}w_nL_n},$$

where $\pi^h_{kl}$ and $\bar\varphi^h_{kl}$ are the profit function and the [export productivity threshold](export-productivity-threshold.md) of sector $h$ at $(Y_l, P^h_l)$. Let

$$A = \sum_{h=1}^{H}\frac{\sigma_h - 1}{\gamma_h}\frac{\mu_h}{\sigma_h}, \qquad \lambda_5 = \frac{A}{1 - A}, \qquad \lambda^h_4 = \Bigl[\frac{\sigma_h}{\mu_h}\frac{\gamma_h}{\gamma_h - (\sigma_h - 1)}\frac{1}{1 + \lambda_5}\Bigr]^{1/\gamma_h}, \qquad \lambda^h_3 = \sigma_h(\lambda^h_4)^{1-\sigma_h},$$

and let $\theta^h_j$ be the remoteness index of the [price-index page](equilibrium-price-index.md), computed with $Y_k = (1 + \lambda_5)w_kL_k$.

**Theorem.** $0 \le A < 1$. Suppose that the numbers

$$\bar\varphi^h_{ij} = \lambda^h_4\Bigl(\frac{Y}{Y_j}\Bigr)^{1/\gamma_h}\frac{w_i\tau^h_{ij}}{\theta^h_j}(f^h_{ij})^{1/(\sigma_h-1)}, \qquad Y_k = (1 + \lambda_5)w_kL_k,$$

are all at least $1$. Then there is exactly one equilibrium. In it, $\pi = \lambda_5$ and $Y_i = (1 + \lambda_5)w_iL_i$; the export productivity thresholds are the numbers $\bar\varphi^h_{ij}$ above; and the sales in $j$ of a sector-$h$ firm of country $i$ with productivity $\varphi$ are

$$x^h_{ij}(\varphi) = \lambda^h_3\Bigl(\frac{Y_j}{Y}\Bigr)^{(\sigma_h-1)/\gamma_h}\Bigl(\frac{\theta^h_j}{w_i\tau^h_{ij}}\Bigr)^{\sigma_h-1}\varphi^{\sigma_h-1} \quad\text{if } \varphi \ge \bar\varphi^h_{ij},$$

while firms below the threshold do not serve $j$.

**Proof.** Since $0 < \sigma_h - 1 < \gamma_h$ and $\sigma_h > 1$, each term of $A$ is less than $\mu_h$, so $0 \le A < \sum_h\mu_h \le 1$.

*Profits are a fixed share of sales.* Fix $h$ (and drop it), $k$, $l$ and $P_l > 0$, and let $\bar\varphi = \bar\varphi_{kl} \ge 1$. By the [threshold page](export-productivity-threshold.md), $x_{kl}(\varphi)$ is a constant times $\varphi^{\sigma-1}$ and $x_{kl}(\bar\varphi) = \sigma f_{kl}$, so $x_{kl}(\varphi) = \sigma f_{kl}(\varphi/\bar\varphi)^{\sigma-1}$. With

$$\int_{\bar\varphi}^\infty\varphi^{\sigma-1}dG = \frac{\gamma}{\gamma-\sigma+1}\bar\varphi^{\sigma-1-\gamma}$$

(computed on the [price-index page](equilibrium-price-index.md)) and $\int_{\bar\varphi}^\infty dG = \bar\varphi^{-\gamma}$,

$$S_{kl} := \int_{\bar\varphi}^\infty x_{kl}\,dG = \frac{\sigma\gamma}{\gamma-\sigma+1}f_{kl}\bar\varphi^{-\gamma}, \qquad \int_{\bar\varphi}^\infty\pi_{kl}\,dG = \frac{S_{kl}}{\sigma} - f_{kl}\bar\varphi^{-\gamma} = \frac{\sigma-1}{\sigma\gamma}S_{kl}.$$

*Sales exhaust sectoral spending.* If $P_l$ is consistent with selection, then by the threshold page $x_{kl}(\varphi) = \mu Y_lP_l^{\sigma-1}p_{kl}(\varphi)^{1-\sigma}$, so

$$\sum_k w_kL_kS_{kl} = \mu Y_lP_l^{\sigma-1}\cdot P_l^{1-\sigma} = \mu Y_l$$

by the defining equation of $P_l$.

*The dividend.* Hence, for any $\pi \ge 0$ with its price indices, world profits are

$$\sum_h\frac{\sigma_h-1}{\sigma_h\gamma_h}\sum_l\mu_hY_l = AY = A(1 + \pi)\sum_nw_nL_n,$$

and the dividend condition reads $\pi = A(1 + \pi)$, whose only solution is $\pi = \lambda_5$. So every equilibrium has $\pi = \lambda_5$ and $Y_k = (1 + \lambda_5)w_kL_k$.

*Thresholds and sales.* With $\pi = \lambda_5$, the [price-index page](equilibrium-price-index.md) gives $P^h_j = \lambda_2Y_j^{1/\gamma - 1/(\sigma-1)}\theta_j$, provided the thresholds at these prices are at least $1$. Substituting into the threshold formula,

$$\bar\varphi_{ij} = \lambda_1\Bigl(\frac{f_{ij}}{Y_j}\Bigr)^{1/(\sigma-1)}\frac{w_i\tau_{ij}}{\lambda_2Y_j^{1/\gamma-1/(\sigma-1)}\theta_j} = \frac{\lambda_1}{\lambda_2Y^{1/\gamma}}\Bigl(\frac{Y}{Y_j}\Bigr)^{1/\gamma}\frac{w_i\tau_{ij}}{\theta_j}f_{ij}^{1/(\sigma-1)},$$

and

$$\bigl(\lambda_1/(\lambda_2Y^{1/\gamma})\bigr)^{\gamma} = \lambda_1^\gamma/(\lambda_2^\gamma Y) = \frac{\sigma}{\mu}\frac{\gamma}{\gamma-\sigma+1}\frac{1}{1+\lambda_5} = \lambda_4^\gamma,$$

using

$$\lambda_1^\gamma = (\sigma/\mu)^{\gamma/(\sigma-1)}(\sigma/(\sigma-1))^\gamma.$$

So the thresholds are the displayed numbers, which are at least $1$ by hypothesis; this makes the prices $P^h_j$ consistent with selection, and by the price-index page they are the only ones. Then

$$x_{ij}(\varphi) = \sigma f_{ij}(\varphi/\bar\varphi_{ij})^{\sigma-1} = \sigma\lambda_4^{1-\sigma}(Y_j/Y)^{(\sigma-1)/\gamma}(\theta_j/(w_i\tau_{ij}))^{\sigma-1}\varphi^{\sigma-1}$$

for $\varphi \ge \bar\varphi_{ij}$, and firms below the threshold make losses in $j$ by the threshold page. Conversely, $\pi = \lambda_5$ with these price indices satisfies the dividend condition by the computation above, so it is an equilibrium, and it is the only one.

## Depends on

- [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md)
- [The export productivity threshold in Chaney's model](export-productivity-threshold.md)
- [The equilibrium price index in Chaney's model](equilibrium-price-index.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, dividends (6), and Section II, "Equilibrium Exports, Thresholds, and Profits", system (9) with $\lambda_3, \lambda_4, \lambda_5$ from footnote 11 (also footnote 21). The source states (9) as the result of solving simultaneously; the page proves it, including the computation of world profits behind $\pi = \lambda_5$. (Read in the published version.)
