# Expected low-noise correlations for genes affected by a shift in root mean

**Model.** Let $G = (V, E)$ be a finite directed acyclic graph with real edge weights $c_{uv}$, and let $o$ be a root (a vertex without parents); other vertices may have no parents either. In an [equilibrium state](is-equilibrium-state.md), on a probability space of its own, the expression levels satisfy the linear structural equations

$$M_v = \sum_{u \in \mathrm{pa}(v)} c_{uv} M_u + \varepsilon_v, \qquad v \ne o,$$

where the root variable $M_o$ and the noise variables $\varepsilon_v$, $v \ne o$, are mutually independent and square-integrable, and each $\varepsilon_v$ has mean $0$ and variance $\sigma_v^2$; a vertex other than $o$ without parents has noise alone as its level. Two states $P$ and $Q$ (for example disease and control) may live on different probability spaces, each with its own root variable and its own noise, whose laws may differ between the states. Write $\Delta_v = \mathbb{E} M_v^{(P)} - \mathbb{E} M_v^{(Q)}$. A pair of genes $v, w$ of a co-expression network is an *expected link* if

$$\Delta_v \Delta_w \operatorname{cov}\bigl(M_v^{(P)}, M_w^{(P)}\bigr) > 0 \quad \text{and} \quad \Delta_v \Delta_w \operatorname{cov}\bigl(M_v^{(Q)}, M_w^{(Q)}\bigr) > 0,$$

i.e. the sign of the within-state correlation agrees with the direction of differential expression, and an *unexpected link* otherwise.

**Claim.** Write $W(u,v)$ for the total weight of directed paths from $u$ to $v$, including the zero-length path of weight $1$ when $u=v$, and put $a_v=W(o,v)$. In each state, $\eta_v=M_v-a_vM_o=\sum_{u\ne o} W(u,v)\varepsilon_u$ is independent of $M_o$, and $\mathbb E M_v=a_v\mathbb E M_o$. The covariance of $M_v$ and $M_w$ is $a_va_w\operatorname{Var}(M_o)+\operatorname{cov}(\eta_v,\eta_w)$, where $\operatorname{cov}(\eta_v,\eta_w)=\sum_{u\ne o}W(u,v)W(u,w)\sigma_u^2$. If every $\sigma_u^2\le s$, its absolute value is at most $s\sum_{u\ne o}|W(u,v)W(u,w)|$. Between the two states $\Delta_v=a_v\Delta_o$, and in each state

$$\Delta_v \Delta_w \operatorname{cov}(M_v, M_w) = a_v^2 a_w^2 \Delta_o^2 \operatorname{Var}(M_o) + a_v a_w \Delta_o^2 \operatorname{cov}(\eta_v, \eta_w).$$

For all $s_P, s_Q > 0$ there is $\sigma_0 > 0$, depending only on the network and on $s_P, s_Q$, such that for any two states with $\mathbb{E} M_o^{(P)} \ne \mathbb{E} M_o^{(Q)}$, $\operatorname{Var} M_o^{(P)} = s_P$, $\operatorname{Var} M_o^{(Q)} = s_Q$ and every noise variance below $\sigma_0^2$ in both states, each pair of genes $v, w$ with $a_va_w\ne0$ (including $v = w$) is an expected link.

**Error estimate.** Let $L$ be a finite set of links, $F \subseteq L$ its false links, and, on a probability space, let $U_\ell$ be the measurable event that link $\ell$ is unexpected, such that no true link is unexpected (probability $0$) and every false link is unexpected with probability $1/2$. These hypotheses on true and false links are separate from the network claim; low noise does not guarantee them. Taking the proportion to be zero when $L$ is empty, twice the expected proportion of unexpected links is the proportion $|F|/|L|$ of false links, and the expected number of false links that are not unexpected is $|F|/2$: removing the unexpected links removes half of the false links on average.

## Remarks

The source's claims beyond the statement above. The paper motivates the proportion of unexpected correlations as a proxy for erroneous links and proposes removing the links classified as unexpected (Results, Mathematical formalism and Estimating error using PUC). The factor-two estimate above uses the explicit probability assumptions in the error estimate.

## Sources

- A. Yambartsev, M. A. Perlin, Y. Kovchegov, N. Shulzhenko, K. L. Mine, X. Dong and A. Morgun, "Unexpected links reflect the noise in networks", Biology Direct 11 (2016), 52, Eq. (1), Definition and Lemma 1. <https://doi.org/10.1186/s13062-016-0155-0> PMCID: PMC5480421.
