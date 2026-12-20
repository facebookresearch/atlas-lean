# Valuation of a discounted recovery paid at default

Use the single-name hazard process model with pricing measure $Q^*$, default time $\tau$, savings account $B$, and reference and full filtrations $\mathbb F$ and $\mathbb G$. Let the survival process $G$ be strictly positive and continuous, with Doob–Meyer decomposition $G=\mu-\nu$ and $d\nu_u=G_u\lambda_u\,du$. For a finite deterministic maturity $T>0$, let $Z$ be a real-valued $\mathbb F$-predictable recovery process on $[0,T]$. Assume $B_{\tau\wedge T}^{-1}Z_{\tau\wedge T}$ and $\int_0^T B_u^{-1}|Z_u|G_u\lambda_u\,du$ are integrable under $Q^*$, and that $\mathbb E_{Q^*}[\int_0^T (B_u^{-1}Z_u)^2\,d\langle\mu\rangle_u]<\infty$, where $\langle\mu\rangle$ is the predictable quadratic variation of $\mu$. For each deterministic $0\le t<T$, almost surely,

$$
\mathbb E_{Q^*}\!\left[\mathbf 1_{\{t<\tau\le T\}}B_\tau^{-1}Z_\tau\mid\mathcal G_t\right]
=\frac{\mathbf 1_{\{t<\tau\}}}{G_t}\mathbb E_{Q^*}\!\left[\int_t^T B_u^{-1}G_u Z_u\lambda_u\,du\mid\mathcal F_t\right].
$$

The payoff on the left is set to zero outside $\{t<\tau\le T\}$ without evaluating $Z$ there.

## Depends on

- [Credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md)

## Proof depends on

- [Hazard process of a default time](hazard-process-of-a-default-time.md)

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, "Pricing and trading credit default swaps in a hazard process model", The Annals of Applied Probability 18(6) (2008), 2495–2529, doi:10.1214/00-AAP520, arXiv:0901.2390v1, Section 2.1.2, equation (6) and the recovery calculation following equation (8) in the proof of Proposition 2.1, reprint pp. 6–7.
