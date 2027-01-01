# Ex-dividend price of a defaultable claim

Let $(X,A,Z,\tau)$ be a claim in the single-name hazard process model, with finite deterministic maturity $T>0$, terminal payoff $X$ on survival beyond $T$, continuous promised dividend process $A$, and predictable recovery process $Z$. Write $S_t$ for its ex-dividend price, $B$ for the savings account, and $G=\mu-\nu$ for its strictly positive, continuous survival process, with $d\nu_u=G_u\lambda_u\,du$. Write $V_u$ for the total variation of $A$ on $[0,u]$. Assume $B_T^{-1}X$, $\int_{(0,T]} B_u^{-1}\,dV_u$, $B_{\tau\wedge T}^{-1}Z_{\tau\wedge T}$, and $\int_0^T B_u^{-1}G_u|Z_u|\lambda_u\,du$ are integrable under $Q^*$. Also assume $\mathbb E_{Q^*}[\int_0^T (B_u^{-1}Z_u)^2\,d\langle\mu\rangle_u]<\infty$, where $\langle\mu\rangle$ is the predictable quadratic variation of $\mu$. Then for each deterministic $0\le t<T$, almost surely,

$$
S_t=\mathbf 1_{\{t<\tau\}}\frac{B_t}{G_t}\,\mathbb E_{Q^*}\!\left[B_T^{-1}G_TX+\int_t^T B_u^{-1}G_u Z_u\lambda_u\,du+\int_{(t,T]} B_u^{-1}G_u\,dA_u\mid\mathcal F_t\right].
$$

## Depends on

- [Credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md)

## Proof depends on

- [Hazard process of a default time](hazard-process-of-a-default-time.md)
- [Valuation of a discounted recovery paid at default](discounted-recovery-at-default.md)
- [Valuation of discounted dividends paid before default](discounted-dividends-before-default.md)

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, "Pricing and trading credit default swaps in a hazard process model", The Annals of Applied Probability 18(6) (2008), 2495–2529, doi:10.1214/00-AAP520, arXiv:0901.2390v1, Section 2.1.2, Proposition 2.1, equations (6)–(7), reprint pp. 6–7.
