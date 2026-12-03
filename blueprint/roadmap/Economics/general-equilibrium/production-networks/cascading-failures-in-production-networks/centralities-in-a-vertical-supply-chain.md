# Centralities in a vertical supply chain

In a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md), consider a vertical chain:

- only industry $1$ sells to the household, with $\beta = e_1$;
- each industry $k < N$ buys only from $k + 1$, with $\omega_{k,k+1} = 1$ and all other $\omega_{kl} = 0$;
- only industry $N$ uses labor, with $\alpha \circ z^{\sigma-1} = e_N$.

Write $\tilde M_k$ and $\mu_k$ for the diagonal entries.

**Theorem.**

$$\tilde\beta_k = \prod_{i=1}^{k-1} \tilde M_i^{\sigma-1}\mu_i^{-\sigma}, \qquad \tilde\alpha_k = \prod_{i=k}^{N} \tilde M_i^{\sigma-1}\mu_i^{1-\sigma}.$$

In particular, if $\tilde M_i^{\sigma-1} = 0$ for some $i < k$, then $\tilde\beta_k = 0$, and if $\tilde M_i^{\sigma-1} = 0$ for some $i \ge k$, then $\tilde\alpha_k = 0$. This is the limiting case of an industry losing all its firms when $\sigma > 1$ and $\phi_i\varepsilon_i < 1$.

**Proof.** Both matrices $D\Omega$ and $E\Omega$, with $D = \tilde M^{\sigma-1}\mu^{-\sigma}$ and $E = \mu^{1-\sigma}\tilde M^{\sigma-1}$, are strictly upper triangular, so the inverses exist and are finite sums.

- *Supplier centrality.* The recursion $\tilde\beta_k = \beta_k + \sum_j \tilde\beta_j D_{jj}\omega_{jk}$ gives $\tilde\beta_1 = 1$ and $\tilde\beta_k = \tilde\beta_{k-1}D_{k-1,k-1}$ for $k \ge 2$.
- *Consumer centrality.* The recursion $\tilde\alpha_k = E_{kk}(a_k + \sum_j \omega_{kj}\tilde\alpha_j)$ gives $\tilde\alpha_N = E_{NN}$ and $\tilde\alpha_k = E_{kk}\tilde\alpha_{k+1}$ for $k < N$.

Unrolling both recursions gives the products. ∎

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [Supplier and consumer centrality depend on customers and suppliers](supplier-and-consumer-centrality-depend-on-customers-and-suppliers.md)

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 3, the path example and Figure 1. Locators are to the working-paper version whose text was read; its numbering differs from the published article, which was not checked. Pages 12–13.
