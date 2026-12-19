# Valuation of discounted dividends paid before default

In the single-name hazard process model, let $Q^*$ be the pricing measure, $B$ the savings account, $H_u=\mathbf 1_{\{\tau\le u\}}$ the default indicator, and $G_u=Q^*(\tau>u\mid\mathcal F_u)$ the strictly positive, continuous survival process. Fix a finite deterministic maturity $T>0$. Let $A$ be a real-valued, continuous, $\mathbb F$-adapted process of finite variation on $[0,T]$, with $A_0=0$. If $V_u$ is the total variation of $A$ on $[0,u]$, assume $\mathbb E_{Q^*}[\int_{(0,T]}B_u^{-1}\,dV_u]<\infty$. Then for each deterministic $0\le t<T$, almost surely,

$$
\mathbb E_{Q^*}\!\left[\int_{(t,T]} B_u^{-1}(1-H_u)\,dA_u\mid\mathcal G_t\right]
=\frac{\mathbf 1_{\{t<\tau\}}}{G_t}\mathbb E_{Q^*}\!\left[\int_{(t,T]} B_u^{-1}G_u\,dA_u\mid\mathcal F_t\right].
$$

The integrals against $A$ and $V$ are pathwise Lebesgue–Stieltjes integrals.

## Depends on

- [Credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md)

## Proof depends on

- [Hazard process of a default time](hazard-process-of-a-default-time.md)

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, "Pricing and trading credit default swaps in a hazard process model", The Annals of Applied Probability 18(6) (2008), 2495–2529, doi:10.1214/00-AAP520, arXiv:0901.2390v1, Section 2.1.2, the calculation for $Y_u=\int_t^u B_v^{-1}\,dA_v$ and the integration-by-parts identity in the proof of Proposition 2.1, reprint pp. 6–7.
