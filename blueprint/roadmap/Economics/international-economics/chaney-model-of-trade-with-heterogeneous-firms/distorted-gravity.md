# Distorted gravity: aggregate exports in Chaney's model

In the [equilibrium of Chaney's model](equilibrium-exports-thresholds-and-dividends.md), under its hypothesis that all export productivity thresholds are at least $1$, let the total exports (f.o.b.) of sector $h$ from country $i$ to country $j$ be the sales in $j$ of all sector-$h$ firms of $i$ above the threshold:

$$X^h_{ij} = w_iL_i\int_{\bar\varphi^h_{ij}}^{\infty}x^h_{ij}(\varphi)\,dG_h(\varphi).$$

**Theorem.**

$$X^h_{ij} = \mu_h\,\frac{Y_i\,Y_j}{Y}\Bigl(\frac{w_i\tau^h_{ij}}{\theta^h_j}\Bigr)^{-\gamma_h}(f^h_{ij})^{-[\gamma_h/(\sigma_h-1) - 1]}.$$

**Proof.** Drop the index $h$. As on the [equilibrium page](equilibrium-exports-thresholds-and-dividends.md),

$$\int_{\bar\varphi_{ij}}^\infty x_{ij}\,dG = \frac{\sigma\gamma}{\gamma-\sigma+1}f_{ij}\bar\varphi_{ij}^{-\gamma}.$$

Substituting the equilibrium threshold

$$\bar\varphi_{ij} = \lambda_4(Y/Y_j)^{1/\gamma}(w_i\tau_{ij}/\theta_j)f_{ij}^{1/(\sigma-1)},$$

$$X_{ij} = w_iL_i\,\frac{\sigma\gamma}{\gamma-\sigma+1}\lambda_4^{-\gamma}\,\frac{Y_j}{Y}\Bigl(\frac{w_i\tau_{ij}}{\theta_j}\Bigr)^{-\gamma}f_{ij}^{1-\gamma/(\sigma-1)}.$$

Since

$$\lambda_4^{-\gamma} = \frac{\mu}{\sigma}\frac{\gamma-\sigma+1}{\gamma}(1 + \lambda_5),$$

the constant is

$$\frac{\sigma\gamma}{\gamma-\sigma+1}\lambda_4^{-\gamma} = \mu(1 + \lambda_5),$$

and $(1 + \lambda_5)w_iL_i = Y_i$ in equilibrium, which gives the formula.

## Depends on

- [Equilibrium exports, thresholds and dividends in Chaney's model](equilibrium-exports-thresholds-and-dividends.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Proposition 1, equation (10), and its proof in the Appendix (aggregate exports as the integral of firm exports above the threshold, the Pareto integral, $\lambda_h = (1 + \lambda_5)\mu_h$ and $Y_i = (1 + \lambda_5)w_iL_i$). (Read in the published version.)
- Proposition 2 of the source (the margin elasticities) is not stated here: its proof sets $\partial\theta_j/\partial\tau_{ij} \approx 0$ for a small or remote exporter (Appendix), so it holds only as an approximation.
