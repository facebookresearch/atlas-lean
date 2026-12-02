# Closed forms of the price index and trade shares under perfect competition

In a [quantitative trade model](quantitative-trade-model.md) under perfect competition, fix an importer $j$, and let $c_{ij} = w_i\tau_{ij}\bar t^{1/(1-\sigma)} \in (0, \infty)$. Assume the following.
- *(G)* The unit labor requirements $\alpha_{\cdot j}(\omega) = (\alpha_{1j}(\omega), \dots, \alpha_{nj}(\omega))$ are distributed across goods with a density: the measure of goods with $\alpha_{\cdot j}(\omega)$ in a Borel set $B \subseteq (0, \infty)^n$ is $\bar N\int_Bg_j(\alpha)\,d\alpha$, with $g_j \ge 0$ and $\int g_j = 1$.
- *(S, labeled)* The set of goods with $c_{ij}\alpha_{ij}(\omega) = c_{i'j}\alpha_{i'j}(\omega)$ for some $i \ne i'$ has measure zero.
- Prices are $p_j(\omega) = \min_ic_{ij}\alpha_{ij}(\omega)$.

**Theorem.** If $P_j \in (0, \infty)$, then

$$P_j^{1-\sigma} = \bar N\sum_{i=1}^n\int_0^{\infty}(c_{ij}\alpha_i)^{1-\sigma}g_{ij}(\alpha_i, c_{1j}, \dots, c_{nj})\,d\alpha_i, \qquad \lambda_{ij} = \frac{\int_0^\infty(c_{ij}\alpha_i)^{1-\sigma}g_{ij}\,d\alpha_i}{\sum_{i'}\int_0^\infty(c_{i'j}\alpha_{i'})^{1-\sigma}g_{i'j}\,d\alpha_{i'}}, \tag{A3, A4}$$

where $g_{ij}(\alpha_i, c) = \int_{\{\alpha_{-i}:\ \alpha_{i'} > \alpha_ic_{ij}/c_{i'j}\ \forall i' \ne i\}}g_j(\alpha)\,d\alpha_{-i}$ (A2).

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Expansion

This page becomes ready once:

- a page is available for the integral with respect to an image measure with a density, $\int_\Omega F(\alpha_{\cdot j}(\omega))\,d\omega = \bar N\int F(\alpha)g_j(\alpha)\,d\alpha$ for measurable $F \ge 0$ (proof prerequisite);
- a page is available for Tonelli's theorem on $(0, \infty) \times (0, \infty)^{n-1}$, to write the integral over the set where $i$ is the lowest-cost source as an iterated integral (proof prerequisite).

Neither is located in the scopes checked (census v3 main references and Public's packet 1435092595278743). Given them, the proof is the source's: by (S), goods split into the sets $\Omega_{ij}$ where $i$ is the strict lowest-cost source; on $\Omega_{ij}$, $p_j(\omega)^{1-\sigma} = (c_{ij}\alpha_{ij}(\omega))^{1-\sigma}$; integrate over each set, and $\lambda_{ij}$ is its share of the sum.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Appendix A, (A1)–(A8) and Lemma 1, pp. 119–120. The source uses complete specialization under R3 from Section II.B; this page states it as the labeled hypothesis (S). Read in the published version.
