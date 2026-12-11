# Exit centralities in vertical and horizontal economies

Under the hypotheses of [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md), with exit centralities $\tilde v_k = -\partial\log C/\partial\log f_k$:

**Theorem.**

1. *Vertical economy* ($\beta = e_1$, $\alpha = e_N$, $\omega_{k,k+1} = 1$ and all other $\omega_{kl} = 0$): $\tilde v_k = 1/(\varepsilon_k - 1)$ for every $k$, while the sales shares are $\tilde\beta_k = \prod_{i<k}\mu_i^{-1}$.
2. *Horizontal economy* ($\Omega = 0$, $\alpha = \mathbf 1$, $\beta = \frac1N\mathbf 1$): $\tilde v_k = \frac{1}{N(\varepsilon_k - 1)}$ and $\tilde\beta_k = \frac1N$.

So in the vertical economy an industry with arbitrarily small sales can have arbitrarily large influence, when $\varepsilon_N \to 1$ or the chain is long and its markups high.

**Proof.**

1. For the vertical chain, $(I - \Omega)^{-1}$ is upper triangular with all entries on and above the diagonal equal to $1$, so $\beta^{\top}(I - \Omega)^{-1} = \mathbf 1^{\top}$, and the formula for $\tilde v$ in GDP with Cobb–Douglas industries and entry gives $\tilde v_k = 1/(\varepsilon_k - 1)$. With $\sigma = 1$, $\tilde M^{\sigma-1} = I$, so the [centralities in a vertical supply chain](centralities-in-a-vertical-supply-chain.md) give $\tilde\beta_k = \prod_{i<k}\mu_i^{-1}$.
2. With $\Omega = 0$, $\tilde\beta = \beta = \frac1N\mathbf 1$ and $\tilde v_k = \beta_k/(\varepsilon_k - 1)$. ∎

The source writes the horizontal exit centrality with a minus sign, as the derivative $\partial\log C/\partial\log f_k$ itself.

## Depends on

- [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md)

## Proof depends on

- [GDP with Cobb–Douglas industries and entry](gdp-with-cobb-douglas-industries-and-entry.md)
- [Centralities in a vertical supply chain](centralities-in-a-vertical-supply-chain.md)

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.3, Propositions 5.2 and 5.3 and Figures 1 and 3. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 20–21.
