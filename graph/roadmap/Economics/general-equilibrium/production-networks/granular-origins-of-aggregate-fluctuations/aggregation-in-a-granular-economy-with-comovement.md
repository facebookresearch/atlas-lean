# Aggregation in a granular economy with comovement

Firms $i = 1, \dots, N$ use labor $L_i$, capital $K_i$ and the aggregate good $X_i$ to produce

$$Q_i = A_i\,\frac{(L_i^{\alpha}K_i^{1-\alpha})^bX_i^{1-b}}{b^b(1-b)^{1-b}},$$

with $\alpha, b \in (0, 1)$ and $A_i > 0$. GDP is $Y = \bigl(\sum_iQ_i^{1/\psi}\bigr)^{\psi} - \sum_iX_i$ with $\psi > 1$. A representative agent has utility $C - L^{1/\xi}$ with $\xi \in (0, 1)$ and $C = Y$, and the allocation solves the planner's problem with $\sum_iK_i = K$ and $\sum_iL_i = L$. Prices equal marginal costs.

**Theorem.**

1. At the optimum, with $p_i$ the price of good $i$ in units of the aggregate good:
    - $Y = \Lambda L^{\alpha}K^{1-\alpha}$, with $\Lambda = \bigl(\sum_iA_i^{1/(\psi-1)}\bigr)^{(\psi-1)/b}$;
    - $\sum_ip_iQ_i = Y/b$;
    - each sales share is

        $$\dfrac{p_iQ_i}{Y} = \dfrac1b\Bigl(\dfrac{A_i}{\Lambda^b}\Bigr)^{1/(\psi-1)}.$$

2. Suppose, in addition, that a fraction $1 - \lambda \in [0, 1)$ of each firm's labor and all capital are fixed in the short run, with $L_i = L_{V,i}^{\lambda}L_{F,i}^{1-\lambda}$. Starting from the optimum, small productivity shocks $\hat A_i = dA_i/A_i$ change the aggregates to first order by

    $$\hat\Lambda = \sum_i\frac{p_iQ_i}{Y}\hat A_i, \qquad \hat Y = \frac{\hat\Lambda}{1 - \alpha\xi}, \qquad \hat L = \xi\hat Y, \qquad \hat w = (1-\xi)\hat Y.$$

    Firm sales change by $\hat S_i = \beta\hat A_i + \bigl(1 - \beta b(1-\alpha\xi)\bigr)\hat Y$, with $\beta = 1/(\psi - b\alpha\lambda - 1 + b)$. The source's equations (29)–(32) give the corresponding responses of production, price, employment and sales per employee.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

A proof must:

- for part 1, solve the planner's problem. Optimizing $X_i$ makes value added a fraction $b$ of sales; the source's footnote 18 is the one-firm case, $\max_XA(L/b)^b(X/(1-b))^{1-b} - X = A^{1/b}L$, a computation analogous to [TFP of the efficient roundabout economy](../distortions-in-production-networks/tfp-of-the-efficient-roundabout-economy.md) with a different normalization. Then allocate $L$ and $K$ across firms against the CES aggregator, which yields $\Lambda$ and the sales shares;
- for part 2:
    - log-linearize the first-order conditions with the quasi-fixed factors;
    - the variable labor responds with elasticity $\lambda$;
    - aggregate labor supply follows from $C - L^{1/\xi}$, with the wage equal to the marginal product of labor;
    - solve the resulting linear system for $\hat Y$ and the firm-level changes.

The derivation is in the source's Appendix B.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 3, equations (18)–(23), footnote 18 and Proposition 4 with equations (24)–(33); derivation in Appendix B. Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed. Pages 13–16 and 33–37.
