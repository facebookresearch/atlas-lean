# Production network with entry and love of variety

An economy $\mathcal E = (\beta, \Omega, \alpha, \varepsilon, \sigma, f, \phi)$ has $N$ industries and one factor, labor, in unit supply and used as numeraire ($w = 1$).

- *Household.* The representative household maximizes

    $$U = \bigl(\sum_k \beta_k^{1/\sigma} c_k^{(\sigma-1)/\sigma}\bigr)^{\sigma/(\sigma-1)},$$

    with $\sigma > 0$ and $\beta_k \ge 0$. The industry composite is

    $$c_k = \bigl(M_k^{-\phi_k}\int_{M_k} c(k,i)^{(\varepsilon_k - 1)/\varepsilon_k}\, di\bigr)^{\varepsilon_k/(\varepsilon_k - 1)}$$

    over the mass $M_k$ of varieties, with $\varepsilon_k > 1$. Here $\phi_k$ sets the love-of-variety effect: $\phi_k = 0$ is Dixit–Stiglitz, and $\phi_k = 1/\varepsilon_k$ removes love of variety.

- *Firms.* Firm $i$ of industry $k$ pays a fixed cost $f_k$ in labor. It then produces with the constant-returns technology

    $$y(k,i) = \Bigl(\alpha_k^{1/\sigma}(z_k\, l(k,i))^{(\sigma-1)/\sigma} + \sum_l \omega_{kl}^{1/\sigma} x(k,i,l)^{(\sigma-1)/\sigma}\Bigr)^{\sigma/(\sigma-1)},$$

    where $x(k,i,l)$ is its composite input from industry $l$, formed like $c_l$, and $z_k$ is labor productivity.

- *Markups.* A markup function $\mu(M, z)$ gives each industry's markup over marginal cost.

A *general equilibrium* given the masses $M = (M_k)$, the productivities $z$ and $\mu$ consists of prices, quantities and the wage such that firms minimize costs and price at the markup, the household maximizes utility subject to its budget (wage income plus profits), the government budget balances, and all markets clear.

Notation:

- $\tilde M$ is the diagonal matrix with entries $M_k^{(1 - \phi_k\varepsilon_k)/(\varepsilon_k - 1)}$, and $\mu$ also denotes the diagonal matrix of markups.
- The *supplier centrality* is

    $$\tilde\beta^{\top} = \beta^{\top}(I - \tilde M^{\sigma-1}\mu^{-\sigma}\Omega)^{-1}.$$

- The *consumer centrality* is

    $$\tilde\alpha = (I - \mu^{1-\sigma}\tilde M^{\sigma-1}\Omega)^{-1}\mu^{1-\sigma}\tilde M^{\sigma-1}(\alpha \circ z^{\sigma-1}),$$

    where $\circ$ is the entrywise product.

- Both assume the inverses exist.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 2 (model, Definitions 2.1–2.3) and Section 3 (Definitions 3.1–3.2). Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose text was read; its numbering differs from the published article, which was not checked; the published wording may differ. Pages 6–11.
