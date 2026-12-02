# Closed forms of the price index, trade shares and profits under monopolistic competition

In a [quantitative trade model](quantitative-trade-model.md) under monopolistic competition, fix countries $i, j$ and use the following notation.
- $\alpha^*_{ij} = \sigma^{\sigma/(1-\sigma)}(\sigma - 1)\dfrac{P_j}{w_i\tau_{ij}}\Bigl(\dfrac{\xi_{ij}h_{ij}(w_i, w_j)}{Y_j}\Bigr)^{1/(1-\sigma)}$ (A16).
- $t_{ij}(\alpha, \phi, a) \in \arg\max_{t \in T_{ij}}\bigl[t(\alpha/a)^{1-\sigma} - m_{ij}(t)\phi\bigr]$ (A17).
- $c_{ij}(\alpha, \phi, a) = w_i\tau_{ij}\frac{\sigma}{\sigma - 1}t_{ij}(\alpha, \phi, a)^{1/(1-\sigma)}\alpha$ (A18).
- $f_{ij}(\alpha, \phi, a) = h_{ij}(w_i, w_j)\xi_{ij}m_{ij}(t_{ij}(\alpha, \phi, a))\phi$ (A19).

Assume the following.
- *(G)* Blueprints of country $i$ have $(\alpha_{ij}, \phi_{ij})$ distributed with density $g_{ij}(\alpha, \phi)$ on $(0, \infty)^2$ across a measure $N_i$ of firms.
- *(Sel, labeled)* A firm with $(\alpha, \phi)$ sells in $j$ exactly when $\alpha < \alpha^*_{ij}\bar\alpha_{ij}(\phi)$, with $\bar\alpha_{ij}$ as in (A20). It then charges $c_{ij}(\alpha, \phi, \alpha^*_{ij})$, and the set of firms earning exactly zero profit in a market has measure zero.

**Theorem.** With $\int_0^{\infty}\!\int_0^{\bar\alpha_{ij}(\phi)\alpha^*_{ij}}$ written $\iint_{ij}$, and assuming these integrals are finite:

$$P_j^{1-\sigma} = \sum_iN_i\iint_{ij}c_{ij}(\alpha, \phi, \alpha^*_{ij})^{1-\sigma}g_{ij}\,d\alpha\,d\phi, \qquad \lambda_{ij} = \frac{N_i\iint_{ij}c_{ij}^{1-\sigma}g_{ij}}{\sum_{i'}N_{i'}\iint_{i'j}c_{i'j}^{1-\sigma}g_{i'j}}, \tag{A22, A23}$$

$$\Pi_j = \sum_i\frac{N_j\iint_{ji}c_{ji}^{1-\sigma}g_{ji}}{\sigma\sum_{i'}N_{i'}\iint_{i'i}c_{i'i}^{1-\sigma}g_{i'i}}\,Y_i - \sum_iN_j\iint_{ji}f_{ji}(\alpha, \phi, \alpha^*_{ji})\,g_{ji}\,d\alpha\,d\phi. \tag{A24}$$

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Expansion

This page becomes ready once:

- a page is available for the integral with respect to an image measure with a density (the integral over firms of a function of $(\alpha_{ij}, \phi_{ij})$ equals $N_i$ times its integral against $g_{ij}$), together with Tonelli's theorem on $(0, \infty)^2$ for the iterated form (proof prerequisites). Neither is located in the scopes checked (census v3 main references and Public's packet 1435092595278743).

Given them, the proof is the source's: (A25)–(A26), the prices (A28)–(A30) and the selection set (A31), then the definition of $\Pi_j$.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Appendix B, (A15)–(A21) and Lemma 2 with its proof, pp. 123–125. The source obtains the selection rule from the envelope theorem and the null zero-profit set from R3 (Section II.B). This page states both as the labeled hypothesis (Sel). Read in the published version.
