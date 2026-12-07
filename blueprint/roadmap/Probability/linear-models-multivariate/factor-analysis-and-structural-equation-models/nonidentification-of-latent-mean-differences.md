# Latent mean differences are not identified without invariance constraints

Write $N(m, v)$ for the normal law with mean $m$ and variance $v$. Consider two groups $g = 1, 2$ and one observed indicator $X = \nu_g + F + \varepsilon$ with unit loading, where $F \sim N(\kappa_g, 1)$ and $\varepsilon \sim N(0, 1)$ are independent: in group $g$ the law of $X$ is the image of $N(\kappa_g, 1) \otimes N(0, 1)$ under $(f, e) \mapsto \nu_g + f + e$. Parameterization A has intercepts $(\nu_1, \nu_2) = (0, 0)$ and latent means $(\kappa_1, \kappa_2) = (0, 1)$; parameterization B has intercepts $(\nu_1, \nu_2) = (0, 2)$ and latent means $(\kappa_1, \kappa_2) = (0, -1)$. Both give $X \sim N(0, 2)$ in group $1$ and $X \sim N(1, 2)$ in group $2$, yet the latent mean difference $\kappa_2 - \kappa_1$ is $+1$ in A and $-1$ in B.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
