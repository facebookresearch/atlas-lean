# Fiscal multiplier with debt-constrained borrowers

In the short-run economy of [aggregate demand and supply after a deleveraging shock](aggregate-demand-and-supply-after-a-deleveraging-shock.md),
add government purchases $\hat G_S$ of the composite good, separable in utility, and lump-sum taxes $\hat T^b_S$ on borrowers. Future taxes on borrowers are
held fixed, and any other fiscal adjustment falls on savers. The short-run equations become

$$\hat C^b_S = \hat I^b_S - \hat D + \gamma_D\pi_S - \gamma_D\beta(i_S - \bar r) - \hat T^b_S,\qquad \pi_S = \kappa\hat Y_S - \varphi\kappa\hat G_S,\qquad \hat Y_S = \chi_s\hat C^s_S + \chi_b\hat C^b_S + \hat G_S,$$

$$\hat I^b_S = \mu\hat Y_S - \omega^{-1}\chi_b^{-1}\chi_s(i_S - \bar r) + \sigma^{-1}\bigl[\omega^{-1}\chi_b^{-1}\chi_s - 1\bigr]\hat G_S,$$

with the saver's equation unchanged and $\varphi$ a constant. Assume $1 - \chi_b(\mu + \kappa\gamma_D) > 0$.

At the zero bound $i_S = 0$, with $\Gamma$ as on the linked page,

$$\hat Y_S = \Gamma - \frac{\chi_b}{1 - \chi_b(\mu + \kappa\gamma_D)}\bigl(\hat D + \hat T^b_S\bigr) + \frac{1 + \omega^{-1}\sigma^{-1}\chi_s - \sigma^{-1}\chi_b - \chi_b\kappa\gamma_D\varphi}{1 - \chi_b(\mu + \kappa\gamma_D)}\hat G_S .$$

*Proof.* Substitute as on the linked page. The coefficients of $\hat D$ and $\hat T^b_S$ are both $-\chi_b/(1 - \chi_b(\mu + \kappa\gamma_D))$. The coefficient of $\hat G_S$
collects the direct term $1$, the borrower-income term $\chi_b\sigma^{-1}[\omega^{-1}\chi_b^{-1}\chi_s - 1]$ and the price term $-\chi_b\gamma_D\varphi\kappa$, which gives the stated
numerator. $\square$

The source states this as its equation (4) in Section VII. The algebra is this page's own; it was checked symbolically against the source's equation (4).

## Depends on

- [Aggregate demand and supply after a deleveraging shock](aggregate-demand-and-supply-after-a-deleveraging-shock.md)

## Proof depends on

None.

## Sources

- G. B. Eggertsson and P. Krugman, "Debt, deleveraging, and the liquidity trap: a Fisher-Minsky-Koo approach", *Quarterly Journal of Economics* 127(3):1469–1513, 2012, <https://doi.org/10.1093/qje/qjs023>, Section VII, equation (4) and footnotes 16–19 (printed pp.1488–1492).
