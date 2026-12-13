# Supplier and consumer centrality depend on customers and suppliers

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), assume the two inverses defining the centralities exist. Let $k, l$ be two industries.

**Theorem.**

1. If $\omega_{jk} = \omega_{jl}$ for every $j$, $\beta_k = \beta_l$, $\mu_k = \mu_l$ and $M_k = M_l$, then $\tilde\beta_k = \tilde\beta_l$.
2. If $\omega_{kj} = \omega_{lj}$ for every $j$, $\alpha_k z_k^{\sigma-1} = \alpha_l z_l^{\sigma-1}$, $\mu_k = \mu_l$ and $M_k = M_l$ (with $\phi_k = \phi_l$ and $\varepsilon_k = \varepsilon_l$, so that $\tilde M_k = \tilde M_l$), then $\tilde\alpha_k = \tilde\alpha_l$.

So supplier centrality depends only on an industry's customers, and consumer centrality only on its suppliers.

**Proof.**

1. Let $D = \tilde M^{\sigma-1}\mu^{-\sigma}$, a diagonal matrix. From $\tilde\beta^{\top}(I - D\Omega) = \beta^{\top}$,

    $$\tilde\beta_k = \beta_k + \sum_j \tilde\beta_j D_{jj}\,\omega_{jk}.$$

    The right side depends on $k$ only through $\beta_k$ and the column $(\omega_{jk})_j$, which agree for $k$ and $l$.

2. Let $E = \mu^{1-\sigma}\tilde M^{\sigma-1}$ and $a = \alpha\circ z^{\sigma-1}$. From $(I - E\Omega)\tilde\alpha = E a$,

    $$\tilde\alpha_k = E_{kk}\Bigl(a_k + \sum_j \omega_{kj}\tilde\alpha_j\Bigr).$$

    The right side depends on $k$ only through $E_{kk}$, $a_k$ and the row $(\omega_{kj})_j$, which agree for $k$ and $l$. ∎

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 3, Propositions 3.2 and 3.3. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose text was read; its numbering differs from the published article, which was not checked; the published wording may differ. Pages 11–12.
