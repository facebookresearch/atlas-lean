# Equilibrium exports, thresholds and dividends in Chaney's model

In [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md), normalize the mass of potential entrants of each sector in country $k$ to $w_kL_k$. An *equilibrium* is a dividend per share $\pi \ge 0$, with incomes $Y_k = (1 + \pi)w_kL_k$ and world output $Y = \sum_k Y_k$, together with, for every sector $h$ and destination $j$, a [price index consistent with selection](equilibrium-price-index.md) $P^h_j$, such that the dividend equals world profits per share:

$$\pi = \frac{\sum_{h=1}^{H}\sum_{k,l=1}^{N}w_kL_k\int_{\bar\varphi^h_{kl}}^{\infty}\pi^h_{kl}(\varphi)\,dG_h(\varphi)}{\sum_{n=1}^{N}w_nL_n},$$

where $\pi^h_{kl}$ and $\bar\varphi^h_{kl}$ are the profit function and the [export productivity threshold](export-productivity-threshold.md) of sector $h$ at $(Y_l, P^h_l)$. Let

$$A = \sum_{h=1}^{H}\frac{\sigma_h - 1}{\gamma_h}\frac{\mu_h}{\sigma_h}, \qquad \lambda_5 = \frac{A}{1 - A}, \qquad \lambda^h_4 = \Bigl[\frac{\sigma_h}{\mu_h}\frac{\gamma_h}{\gamma_h - (\sigma_h - 1)}\frac{1}{1 + \lambda_5}\Bigr]^{1/\gamma_h}, \qquad \lambda^h_3 = \sigma_h(\lambda^h_4)^{1-\sigma_h},$$

and let $\theta^h_j$ be the remoteness index of the [price-index page](equilibrium-price-index.md), computed with $Y_k = (1 + \lambda_5)w_kL_k$.

**Theorem.** Suppose that the numbers

$$\bar\varphi^h_{ij} = \lambda^h_4\Bigl(\frac{Y}{Y_j}\Bigr)^{1/\gamma_h}\frac{w_i\tau^h_{ij}}{\theta^h_j}(f^h_{ij})^{1/(\sigma_h-1)}, \qquad Y_k = (1 + \lambda_5)w_kL_k,$$

all exceed $1$. Then in equilibrium $\pi = \lambda_5$ and $Y_i = (1 + \lambda_5)w_iL_i$; the export productivity thresholds are the numbers $\bar\varphi^h_{ij}$ above; and the sales in $j$ of a sector-$h$ firm of country $i$ with productivity $\varphi$ are

$$x^h_{ij}(\varphi) = \lambda^h_3\Bigl(\frac{Y_j}{Y}\Bigr)^{(\sigma_h-1)/\gamma_h}\Bigl(\frac{\theta^h_j}{w_i\tau^h_{ij}}\Bigr)^{\sigma_h-1}\varphi^{\sigma_h-1} \quad\text{if } \varphi \ge \bar\varphi^h_{ij},$$

while firms below the threshold do not serve $j$.


## Depends on

- [Chaney's multi-country model of trade with heterogeneous firms](chaney-model.md)
- [The export productivity threshold in Chaney's model](export-productivity-threshold.md)
- [The equilibrium price index in Chaney's model](equilibrium-price-index.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, dividends (6), and Section II, "Equilibrium Exports, Thresholds, and Profits", system (9) with $\lambda_3, \lambda_4, \lambda_5$ from footnote 11 (also footnote 21). (Read in the published version.)
