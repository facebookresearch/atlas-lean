# Labor shares summarize the network under Cobb–Douglas

In the competitive limit of [competitive networks are equivalent to reweighted household demand](competitive-networks-are-equivalent-to-reweighted-household-demand.md), let $\sigma = 1$, so that every technology and the household's preferences are Cobb–Douglas, with labor shares $\alpha_k$ and input shares $\omega_{kl}$ summing to one for each industry.

**Theorem.** Up to an additive constant,

$$\log C(z) = \tilde\beta^{\top}(\alpha\circ\log z) = \sum_k \frac{w\,l_k}{\mathrm{GDP}}\,\log z_k,$$

where $\tilde\beta^{\top} = \beta^{\top}(I - \Omega)^{-1}$ and $w\,l_k/\mathrm{GDP}$ is industry $k$'s labor bill as a share of GDP. So the $N^2$ network parameters enter only through $N$ labor shares.

## Depends on

- [Competitive networks are equivalent to reweighted household demand](competitive-networks-are-equivalent-to-reweighted-household-demand.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- write the Cobb–Douglas unit costs in logs with the wage as numeraire, $\log p = -\alpha\circ\log z + \Omega\log p + \text{const}$, solve with $(I - \Omega)^{-1}$, and aggregate with the household's weights;
- show that $\tilde\beta_k\alpha_k$ is industry $k$'s labor bill over GDP: in the competitive Cobb–Douglas economy, sales shares are $\tilde\beta$ and labor takes the fraction $\alpha_k$ of industry $k$'s sales.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Appendix A, Lemmas A.2 and A.3 (the latter is the statement of [competitive networks are equivalent to reweighted household demand](competitive-networks-are-equivalent-to-reweighted-household-demand.md)). Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 38–40.
