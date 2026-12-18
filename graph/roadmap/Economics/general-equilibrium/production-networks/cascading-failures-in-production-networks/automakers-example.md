# An industry hurt by a shock to its competitor

Consider a [production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md) with four industries, read from the source's Figure 4 (arrows from supplier to user):

- industry $A_3$ supplies industries $A_1$ and $A_2$, which use no labor ($\alpha_1 = \alpha_2 = 0$);
- $A_3$ and $A_4$ use labor ($\alpha_3 = \alpha_4 = 1$);
- the household buys from $A_1$, $A_2$ and $A_4$, with $\beta = (1/3, 1/3, 0, 1/3)$;
- $A_1$ and $A_3$ have monopolistically competitive firms with Dixit–Stiglitz varieties, constant markups and free entry, while $A_2$ and $A_4$ are perfectly competitive.

**Theorem.** Let $\sigma > 1$. There is a critical value $\varepsilon_3^*$ such that the sales of $A_2$ fall in response to an increase in the fixed cost $f_1$ of $A_1$ if and only if $\varepsilon_3 < \varepsilon_3^*$.

So a negative shock to $A_1$ helps $A_2$ through household substitution when the common supplier $A_3$ is competitive, and hurts $A_2$ through exit at $A_3$ when $A_3$'s external economies are strong.

## Depends on

- [Production network with entry and love of variety](production-network-with-entry-and-love-of-variety.md)

## Proof depends on

- [Equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md)

## Proof sketch

A proof must:

- write the sales of $A_2$ as $p_2y_2 = \frac13\,\tilde M_3^{\sigma-1}\mu_3^{1-\sigma}P_c^{\sigma}C$, so that, with $\tilde M_3 = M_3^{1/(\varepsilon_3 - 1)}$,

    $$\frac{d\log(p_2y_2)}{d\log f_1} = (\sigma - 1)\Bigl(\frac{1}{\varepsilon_3 - 1}\frac{d\log M_3}{d\log f_1} - \frac{d\log C}{d\log f_1}\Bigr);$$

- solve the three-equation linear system for $(d\log M_1, d\log M_3, d\log C)/d\log f_1$ from the free-entry conditions of $A_1$ and $A_3$ and the price index, as in [equilibrium cascades and exit centrality](equilibrium-cascades-and-exit-centrality.md);
- show that the sign of the expression above changes exactly once as $\varepsilon_3$ varies over $(1, \infty)$, which defines $\varepsilon_3^*$.

## Sources

- D. R. Baqaee, "Cascading failures in production networks", *Econometrica* 86(5):1819–1838, 2018, <https://doi.org/10.3982/ECTA15280>: Section 5.4.1 (example inspired by the automakers, Figure 4, read from the rendered page), Proposition 5.4, and Appendix C, Proposition C.1 with its proof. Locators are to the working paper in the Society for Economic Dynamics 2016 Meeting Papers (no. 402), whose numbering differs from the published article; the published wording may differ. Pages 22 and 50–52.
