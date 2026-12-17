# Ex-dividend price of a fixed-spread credit default swap

In the single-name hazard process model, take a unit-notional credit default swap with finite deterministic maturity $T>0$, deterministic spread $\kappa\in\mathbb R$ paid continuously until default or maturity, and real-valued $\mathbb F$-predictable protection payment $\delta$ on $[0,T]$. Thus the claim has no terminal survival payoff, its promised dividend process is $A_u=-\kappa u$, and its recovery is $Z_u=\delta_u$. With savings account $B$ and strictly positive, continuous survival process $G=\mu-\nu$, write $d\nu_u=G_u\lambda_u\,du$. Assume $B_{\tau\wedge T}^{-1}\delta_{\tau\wedge T}$, $\int_0^T B_u^{-1}G_u|\delta_u|\lambda_u\,du$, and $\int_0^T |\kappa|B_u^{-1}\,du$ are integrable under $Q^*$, and that $\mathbb E_{Q^*}[\int_0^T (B_u^{-1}\delta_u)^2\,d\langle\mu\rangle_u]<\infty$, where $\langle\mu\rangle$ is the predictable quadratic variation of $\mu$. For each deterministic $t\in[0,T]$, the ex-dividend price satisfies, almost surely,

$$
S_t(\kappa)=\mathbf 1_{\{t<\tau\}}\frac{B_t}{G_t}\,\mathbb E_{Q^*}\!\left[\int_t^T B_u^{-1}G_u(\delta_u\lambda_u-\kappa)\,du\mid\mathcal F_t\right].
$$

At $t=T$ the time integral is empty and the ex-dividend price is zero.

## Depends on

- [Credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md)

## Proof depends on

- [Ex-dividend price of a defaultable claim](ex-dividend-price-of-a-defaultable-claim.md)

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, "Pricing and trading credit default swaps in a hazard process model", The Annals of Applied Probability 18(6) (2008), 2495–2529, doi:10.1214/00-AAP520, arXiv:0901.2390v1, Section 2.1.3, Definition 2.5 and Corollary 2.3, equation (27), reprint pp. 11–12.
