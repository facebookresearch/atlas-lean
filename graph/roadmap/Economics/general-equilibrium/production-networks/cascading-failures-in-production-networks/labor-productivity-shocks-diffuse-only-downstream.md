# Labor productivity shocks diffuse only downstream

In the competitive limit of [competitive networks are equivalent to reweighted household demand](competitive-networks-are-equivalent-to-reweighted-household-demand.md), suppose there is a directed walk in the network $\Omega$ from industry $k$ to industry $l$ (so $l$ is upstream of $k$), but none from $l$ to $k$.

**Theorem.** With $w$ the wage, $P_c$ the household price index, and $p_l y_l$ industry $l$'s sales,

$$\frac{d \log(p_l y_l)}{d \log z_k} = (1 - \sigma)\,\frac{d \log(w/P_c)}{d \log z_k}.$$

So a labor productivity shock to a customer affects an upstream industry only through the real wage.

If moreover each industry's labor and input share parameters sum to one, $\alpha_k + \sum_l\omega_{kl} = 1$ for every $k$, then at the steady state $z = \mathbf 1$ the supplier centralities are proportional to sales: $\tilde\beta_k/\tilde\beta_l = p_k y_k/(p_l y_l)$.

## Depends on

- [Competitive networks are equivalent to reweighted household demand](competitive-networks-are-equivalent-to-reweighted-household-demand.md)

## Proof depends on

- [Profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md)
- [Supplier and consumer centrality depend on customers and suppliers](supplier-and-consumer-centrality-depend-on-customers-and-suppliers.md)

## Proof sketch

A proof must use the sales-share formula of [profits in terms of supplier and consumer centrality](profits-in-terms-of-supplier-and-consumer-centrality.md), $p_l y_l = P_c C\,(w/P_c)^{1-\sigma}\tilde\beta_l\tilde\alpha_l$, and show two things:

- $\tilde\beta_l$ does not depend on $z$, since with $M = \mu = I$ it is $\beta^{\top}(I-\Omega)^{-1}e_l$;
- $\tilde\alpha_l$ does not depend on $z_k$, because no walk leads from $l$ to $k$, so the $k$-th entry of the $l$-th row of $(I - \Omega)^{-1}$ vanishes.

Nominal GDP is the wage bill, constant in the numeraire. For the steady-state ratio: with $M = \mu = I$ and $z = \mathbf 1$, $\tilde\alpha = (I - \Omega)^{-1}\alpha = \mathbf 1$ under the share normalization, since $(I - \Omega)\mathbf 1 = \alpha$. So every industry price equals the wage, and $\tilde\beta_i \propto p_i^{\sigma}y_i$ from the profit page gives the ratio.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 4, the corollary to Theorem 4.1 and Proposition 4.2. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Page 15.
