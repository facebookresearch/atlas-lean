# Local price-index identity along a path of equilibria

Let a [quantitative trade model](quantitative-trade-model.md) satisfy R3 with trade elasticity $\varepsilon < 0$, and fix a country $j$. Let $s \mapsto e(s)$, $s \in (0, 1)$, be a path of equilibria along which every exogenous and endogenous variable is positive, finite and differentiable in $s$, and along which $\tau_{jj}$, $\xi_{jj}$, $Y_j$ and $w_j$ are constant. Write $d$ for $d/ds$, $p = \ln P_j$, $\ell_i = \ln\lambda_{ij}$, $x_i = \ln(w_i\tau_{ij})$ and $\nu_i = \ln N_i$. *(Hypotheses (D-PC) and (D-MC) below are labeled; they are the reduced forms that the source's Lemmas 1–2 provide.)*

**(D-PC) Perfect competition.** There is a $C^1$ function $\Phi_j$ on $(0, \infty)^n$, depending only on structural parameters, such that at every $(w, N, \tau)$ the price index and the shares are $P_j^{1-\sigma} = \Phi_j(c_{1j}, \dots, c_{nj})$ and $\lambda_{ij} = \partial\ln\Phi_j/\partial\bigl((1 - \sigma)\ln c_{ij}\bigr)$ (Shephard's lemma), where $c_{ij} = w_i\tau_{ij}\bar t^{1/(1-\sigma)}$.

**(D-MC) Monopolistic competition.** There are differentiable functions $I_i\colon(0, \infty) \to (0, \infty)$, depending only on structural parameters, such that, with $\gamma_i = d\ln I_i/d\ln a$ evaluated at $\alpha^*_{ij}$:
- at every $(w, N, \tau)$, $P_j^{1-\sigma} = \sum_iN_i(w_i\tau_{ij})^{1-\sigma}I_i(\alpha^*_{ij})$ and $\lambda_{ij} = N_i(w_i\tau_{ij})^{1-\sigma}I_i(\alpha^*_{ij})/P_j^{1-\sigma}$;
- the cutoffs satisfy $\ln\alpha^*_{ij} = \ln P_j - x_i + \bigl(\ln\xi_{ij} + \ln h_{ij}(w_i, w_j) - \ln Y_j\bigr)/(1 - \sigma) + \text{const}$;
- within the import demand system ($w$, $N$, $Y_j$ fixed), $P_j$ is a differentiable function of $\tau_{\cdot j}$ solving the first display;
- $1 - \sigma - \sum_i\lambda_{ij}\gamma_i \ne 0$.

**Theorem.**

1. Under (D-PC): $dp = -\varepsilon^{-1}\,d\ell_j$ along the path.
2. Under (D-MC), without using R3: $(1 - \sigma - \gamma_j)\,dp = -d\ell_j + d\nu_j$.
3. Under (D-MC), suppose $n \ge 3$ and $\partial\ln P_j/\partial\ln\tau_{i'j} \ne 0$ in the import demand system for every $i' \ne j$. Then R3 gives $\gamma_i = 1 - \sigma - \varepsilon$ for every $i$, and $dp = \varepsilon^{-1}(-d\ell_j + d\nu_j)$.

**Proof.** (1) By (D-PC) and the chain rule, $dp = \sum_i\lambda_{ij}\,dx_i$, because $d\ln c_{ij} = dx_i$. The ratio $X_{ij}/X_{jj} = \lambda_{ij}/\lambda_{jj}$ depends on $(w, \tau)$ only through $c_{\cdot j}$, so its partial elasticity in $\tau_{i'j}$ equals its partial in $\ln c_{i'j}$. R3 gives $\partial\ln(\lambda_{ij}/\lambda_{jj})/\partial\ln c_{i'j} = \varepsilon$ if $i' = i$ and $0$ if $i' \ne i$, for $i, i' \ne j$. Since $dx_j = 0$, the chain rule gives $d\ell_i - d\ell_j = \varepsilon\,dx_i$ for every $i$ (trivially for $i = j$). Hence $dp = \varepsilon^{-1}\sum_i\lambda_{ij}(d\ell_i - d\ell_j) = -\varepsilon^{-1}d\ell_j$, using $\sum_i\lambda_{ij} = 1$ and $\sum_i\lambda_{ij}\,d\ell_i = d\sum_i\lambda_{ij} = 0$.

(2) Write $a_i = \ln\alpha^*_{ij}$. Differentiating the two displays of (D-MC) gives

$$(1 - \sigma)\,dp = \sum_i\lambda_{ij}\bigl[d\nu_i + (1 - \sigma)dx_i + \gamma_i\,da_i\bigr], \qquad d\ell_i - d\ell_j = d\nu_i - d\nu_j + (1 - \sigma)(dx_i - dx_j) + \gamma_i\,da_i - \gamma_j\,da_j.$$

Multiply the second by $\lambda_{ij}$, sum over $i$ and use $\sum_i\lambda_{ij}\,d\ell_i = 0$: $-d\ell_j = (1 - \sigma)dp - d\nu_j - (1 - \sigma)dx_j - \gamma_j\,da_j$. Along the path $dx_j = 0$, and $da_j = dp$ because $\xi_{jj}$, $w_j$ (hence $h_{jj}$) and $Y_j$ are constant. This gives (2).

(3) Fix $i' \ne j$ and vary $\tau_{i'j}$ alone in the import demand system, writing $\pi = \partial\ln P_j/\partial\ln\tau_{i'j}$. Then $\partial x_k = \delta_{ki'}$ and $\partial a_k = \pi - \delta_{ki'}$. The two identities of (2) give, for $i \ne j$, $\partial\ln(\lambda_{ij}/\lambda_{jj})/\partial\ln\tau_{i'j} = (1 - \sigma)\delta_{ii'} + \gamma_i(\pi - \delta_{ii'}) - \gamma_j\pi$. For $i \ne i'$, R3 makes this $0$, so $(\gamma_i - \gamma_j)\pi = 0$, and $\pi \ne 0$ gives $\gamma_i = \gamma_j$. Since $n \ge 3$, every $i \ne j$ has some $i' \notin \{i, j\}$, so $\gamma_i = \gamma_j$ for all $i$. Then the case $i' = i$ gives $\varepsilon = 1 - \sigma - \gamma_j$, and (2) becomes the claim.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

No page: the proof uses the chain rule on the labeled reduced forms, as shown above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Appendix A, Lemma 1 and Steps 2–4 of the proof of Proposition 1, (A3)–(A4), (A10)–(A14), pp. 119–122; Appendix B, Lemma 2 and Steps 2–4, (A22)–(A23), (A33)–(A39), pp. 123–127; and Section III.B, pp. 110–111. **Labeled hypotheses:** (D-PC) and (D-MC) state, as hypotheses, the reduced forms and differentiability that the source obtains from its Lemmas 1–2 by differentiating integrals with moving limits. They are not derived here from primitives. For (D-MC), the differentiability of the cutoff integrals, with $\gamma_i$ their elasticities, is proved on *Derivative of a cutoff integral* under labeled domination and continuity hypotheses. The representation itself is *Closed forms under monopolistic competition* (not_ready). For (D-PC), the integrals run over regions of $\mathbb R^n$ whose boundaries move with costs. No reduction to a single moving scalar limit has been established here, and the differentiation needs a multi-dimensional moving-region result. **Disclosures:** part 1 uses Shephard's lemma in place of the source's Step 2 computation (A11). Part 2, the source's identity before R3 is used (equivalently, the expression on p. 111), is derived here directly. Part 3 states its hypotheses explicitly: a third exporting country ($n \ge 3$) and $\partial\ln P_j/\partial\ln\tau_{i'j} \ne 0$ (the published page prints "$> 0$"). Read in the published version.
