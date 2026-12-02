# Import-demand elasticities and the welfare differential in the Ricardian case

In a [quantitative trade model](quantitative-trade-model.md) under perfect competition, fix techniques ($\underline t = \bar t = 1$) and let unit labor requirements not depend on the destination, $\alpha_{ij}(\omega) = \alpha_i(\omega)$. Fix an importer $j$ and write $c_{ij} = w_i\tau_{ij}$. *Labeled hypothesis (R).* There are functions $J_i$ of $c_{\cdot j} = (c_{1j}, \dots, c_{nj}) \in (0, \infty)^n$, positive and differentiable in $(\ln c_{1j}, \dots, \ln c_{nj})$ and depending only on structural parameters, such that

$$X_{ij} = \frac{c_{ij}^{1-\sigma}J_i(c_{\cdot j})}{\sum_{i'}c_{i'j}^{1-\sigma}J_{i'}(c_{\cdot j})}\,Y_j \tag{14}$$

(in the source, $J_i(c) = \int_0^\infty\alpha^{1-\sigma}g_i(\alpha, c)\,d\alpha$). Write $\gamma^{ij}_{i'} = \partial\ln J_i/\partial\ln c_{i'j}$.

**Theorem.**

1. For an importer $j$ and exporters $i, i' \ne j$, the partial elasticities of the import demand system are

    $$\varepsilon^j_{ii'} = \frac{\partial\ln(X_{ij}/X_{jj})}{\partial\ln\tau_{i'j}} = \begin{cases}1 - \sigma + \gamma^{ij}_i - \gamma^{jj}_i & i' = i,\\ \gamma^{ij}_{i'} - \gamma^{jj}_{i'} & i' \ne i.\end{cases} \tag{15}$$

2. Along any differentiable path of $(w, \tau)$ with $w_j$ and $\tau_{jj}$ constant,

    $$d\ln\lambda_{ij} - d\ln\lambda_{jj} = (1 - \sigma + \gamma^{ij}_i - \gamma^{jj}_i)\,d\ln c_{ij} + \sum_{i' \ne i, j}(\gamma^{ij}_{i'} - \gamma^{jj}_{i'})\,d\ln c_{i'j}.$$

3. If moreover, along the path, $d\ln W_j = -\sum_i\lambda_{ij}\,d\ln c_{ij}$ and every $1 - \sigma + \gamma^{ij}_i - \gamma^{jj}_i \ne 0$, then

    $$d\ln W_j = -\sum_{i=1}^n\lambda_{ij}\Bigl[\frac{d\ln\lambda_{ij} - d\ln\lambda_{jj}}{1 - \sigma + \gamma^{ij}_i - \gamma^{jj}_i} - \sum_{i' \ne i, j}\frac{\gamma^{ij}_{i'} - \gamma^{jj}_{i'}}{1 - \sigma + \gamma^{ij}_i - \gamma^{jj}_i}\,d\ln c_{i'j}\Bigr]. \tag{16}$$

    (The term $i = j$ is $0$ because $d\ln c_{jj} = 0$.)

**Proof.** By (14),

$$\ln(X_{ij}/X_{jj}) = (1 - \sigma)(\ln c_{ij} - \ln c_{jj}) + \ln J_i - \ln J_j,$$

which depends on $(w, \tau)$ only through $c_{\cdot j}$.

(1) For $i' \ne j$, $\partial\ln c_{k j}/\partial\ln\tau_{i'j} = \delta_{ki'}$. Differentiate.

(2) The chain rule along the path, with $d\ln c_{jj} = 0$ and $\lambda_{ij}/\lambda_{jj} = X_{ij}/X_{jj}$.

(3) Solve (2) for $d\ln c_{ij}$ when $i \ne j$ and substitute into $d\ln W_j = -\sum_i\lambda_{ij}\,d\ln c_{ij}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

No page: the proof differentiates the labeled reduced form (14), as shown above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section III.A, (13)–(16) and fn. 16, pp. 106–108, and Appendix A, (A11)–(A13), pp. 121–122. The page states the differentiability of the integrals $J_i$ as the labeled hypothesis (R). For part 3 it states the welfare differential $d\ln W_j = -\sum_i\lambda_{ij}\,d\ln c_{ij}$ (the source's Steps 1–2) as a hypothesis. Deriving (R) from conditions on the density $g$ would differentiate integrals over regions of $\mathbb R^n$ whose boundaries move with $c$. It is not claimed here. No reduction to a single moving scalar limit has been established here; the derivation needs a multi-dimensional moving-region differentiation result. Read in the published version.
