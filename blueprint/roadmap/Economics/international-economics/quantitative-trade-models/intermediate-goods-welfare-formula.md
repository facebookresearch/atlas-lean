# Welfare formula with tradable intermediate goods under perfect competition

Modify a [quantitative trade model](quantitative-trade-model.md) under perfect competition so that all goods are aggregated, by the same Dixit–Stiglitz aggregator as final consumption, into an intermediate good whose price in country $i$ is $P_i$.

- **Costs.** Marginal costs are $c_{ij}(\omega) = \tau_{ij}w_i^{\beta}P_i^{1-\beta}\alpha_{ij}(\omega)$ $\bar t^{1/(1-\sigma)}$, with $\beta \in (0, 1]$.
- **Shares and restrictions.** $\lambda_{ij}$ is the share of $j$'s total spending on goods (final and intermediate) that goes to $i$, and $W_j = w_jL_j/P_j$ is real income. The import demand system, now a map from $(w, P, N, \tau)$, satisfies R3 with trade elasticity $\varepsilon < 0$.
- *Labeled hypotheses.*
    - (D-PC) holds with $c_{ij} = \tau_{ij}w_i^{\beta}P_i^{1-\beta}\bar t^{1/(1-\sigma)}$: $P_j^{1-\sigma} = \Phi_j(c_{1j}, \dots, c_{nj})$ with Shephard's lemma.
    - There is a path of equilibria $s \mapsto e(s)$, $s \in [0, 1]$, after foreign shocks in $j$, with $w_j = 1$ and $\tau_{jj}$, $L_j$ constant, differentiable on $(0, 1)$, with $W_j$ and $\lambda_{jj}$ positive and continuous on $[0, 1]$.

**Theorem.** $\hat W_j = \hat\lambda_{jj}^{1/(\varepsilon\beta)}$.

**Proof.** Write $p = \ln P_j$, $\ell_i = \ln\lambda_{ij}$ and $x_i = \ln c_{ij}$.

- By Shephard's lemma and the chain rule, $dp = \sum_i\lambda_{ij}\,dx_i$.
- The ratio $\lambda_{ij}/\lambda_{jj}$ depends on $(w, P, \tau)$ only through $c_{\cdot j}$, and $\partial x_k/\partial\ln\tau_{i'j} = \delta_{ki'}$. So R3 gives $d\ell_i - d\ell_j = \varepsilon(dx_i - dx_j)$ for every $i$.
- Since $w_j = 1$ and $\tau_{jj}$ is constant, $dx_j = (1 - \beta)\,dp$.

Hence

$$dp = \sum_i\lambda_{ij}\bigl[\varepsilon^{-1}(d\ell_i - d\ell_j) + dx_j\bigr] = -\varepsilon^{-1}d\ell_j + (1 - \beta)\,dp,$$

using $\sum_i\lambda_{ij}\,d\ell_i = 0$. So $dp = -d\ell_j/(\varepsilon\beta)$. Since $w_jL_j = L_j$ is constant, $d\ln W_j = -dp = d\ln\lambda_{jj}/(\varepsilon\beta)$. Apply [integrating the local welfare formula](integrating-the-local-welfare-formula.md) with $\varepsilon\beta$ in place of $\varepsilon$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

- [Integrating the local welfare formula](integrating-the-local-welfare-formula.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section IV.B, pp. 115–116 (the cost function with intermediate share $1 - \beta$, the import demand system defined on $(w, P, N, \tau)$ in fn. 28, and "$\hat W_j = \hat\lambda_{jj}^{1/(\varepsilon\beta)}$ under perfect competition"). **Derived:** the source refers to its online Appendix for the derivation. This page derives the perfect-competition formula under the labeled reduced-form and path hypotheses. The monopolistic-competition formula is not stated here: its exponent uses the elasticities of $\lambda_{jj}$ with respect to the domestic fixed cost and the entry cost given in fn. 29, which the source reads from equation (23) of the Pareto case. Read in the published version.
