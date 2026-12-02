# Integrated equilibrium of the two-country quality model

In the setting of the [trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md), with countries $R, P$, populations $N^R, N^P > 0$, income distributions $G^R, G^P$, two qualities $0 < L < H$ and common $f_q > 0$, $c_q$, $\theta_q \in (0, 1)$, suppose that trade is costless, $t_L = t_H = 0$, so that $\lambda_L = \lambda_H = 1$. Write $\phi_q(y) = e^{(y - c_q)q - \theta_q}$ and $x_q = f_qq/\theta_q$.

- **World economy.** The world population is $N^W = N^R + N^P$ and the world income distribution is the mixture $G^W = (N^RG^R + N^PG^P)/N^W$, with expectation $\mathbb E^W = (N^R\mathbb E^R + N^P\mathbb E^P)/N^W$.
- **Integrated equilibrium.** The *integrated equilibrium* is the pair $(\bar n_L, \bar n_H)$ of total numbers of varieties of the two qualities given by the [autarky equilibrium with both segments active](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md) of an economy with population $N^W$ and income distribution $G^W$. That page shows it exists and is unique. With costless trade the effective number of varieties of quality $q$ is $\bar n_q$ in both countries, whatever the split $\bar n_q = n^R_q + n^P_q$ of production between them.
- **National demands.** The aggregate demand in country $k$ for a typical variety of quality $q$ at the integrated equilibrium is

    $$\bar d^k_q = \frac{N^k}{\bar n_q}\,\mathbb E^k\Bigl[\frac{\bar n_q^{\theta_q}\phi_q(y)}{\bar n_L^{\theta_L}\phi_L(y) + \bar n_H^{\theta_H}\phi_H(y)}\Bigr] \qquad (k = R, P,\ q = L, H). \tag{18}$$

    They satisfy $\bar d^R_q + \bar d^P_q = x_q$, because the integrated-equilibrium conditions say $N^W\,\mathbb E^W[\bar n_q^{\theta_q - 1}\phi_q/(\cdots)] = x_q$.

## Depends on

- [Trade equilibrium with incomplete specialization and two quality levels](../income-distribution-and-product-quality/trade-equilibrium-with-incomplete-specialization.md)
- [Unique autarky equilibrium with two quality levels](../income-distribution-and-product-quality/unique-autarky-equilibrium-with-two-qualities.md)

## Proof depends on

No page: a definition has no proof.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section V.A, pp. 744–745: with $\tau_H = \tau_L = 0$, $\lambda_H = \lambda_L = 1$, "the effective number of varieties with quality $q$ is the same in both countries, that is, $\tilde n^R_q = \tilde n^P_q = n^R_q + n^P_q$"; the aggregate numbers are solved from "the autarky equilibrium conditions for an economy with population $N^R + N^P$ and an income distribution that is the composite of the separate distributions"; and the national demands (18). The identity $\bar d^R_q + \bar d^P_q = x_q$ is the page's remark. The source calls the indeterminate location of production "without consequence for any aggregate variables"; the page does not define a location. Read in the published version (extracted text).
