# Pricing credit default swaps in a hazard process model

Consider [credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md): the reference filtration $\mathbb{F}$, the full filtration $\mathbb{G}$, the measure $Q^*$, the survival process $G$ (positive and continuous, with $d\nu_t = \upsilon_t \, dt$ in its Doob–Meyer decomposition $G = \mu - \nu$), the default intensity $\lambda = \upsilon / G$, defaultable claims $(X, A, Z, \tau)$ with their ex-dividend prices $S_t$, and the stylized swap with spread $\kappa$.

**Theorem.**

1. For $t \in [0, T)$,

    $$
    S_t = \mathbf{1}_{\{t < \tau\}} \frac{B_t}{G_t} E_{Q^*}\Big( B_T^{-1} G_T X + \int_t^T B_u^{-1} G_u (Z_u \lambda_u \, du + dA_u) \;\Big|\; \mathcal{F}_t \Big).
    $$

2. A stylized credit default swap with protection payment $\delta$ (an $\mathbb{F}$-predictable process), continuously paid spread $\kappa$ and maturity $T$ is the claim $(0, A, Z, \tau)$ with $A_t = -\kappa t$ and $Z_t = \delta_t$. Its price is

    $$
    S_t(\kappa) = \mathbf{1}_{\{t < \tau\}} \frac{B_t}{G_t} E_{Q^*}\Big( \int_t^T B_u^{-1} G_u (\delta_u \lambda_u - \kappa) \, du \;\Big|\; \mathcal{F}_t \Big).
    $$

3. The market spread at time $s$, the rate $\kappa(s, T)$ at which the protection and premium legs have equal value, is

    $$
    \kappa(s, T) = \frac{E_{Q^*}\big( \int_s^T B_u^{-1} G_u \delta_u \lambda_u \, du \mid \mathcal{F}_s \big)}{E_{Q^*}\big( \int_s^T B_u^{-1} G_u \, du \mid \mathcal{F}_s \big)},
    $$

    and a swap entered at $s$ is worth

    $$
    S_t(\kappa(s, T)) = \mathbf{1}_{\{t < \tau\}} (\kappa(t, T) - \kappa(s, T)) \tilde A(t, T)
    $$

    at $t \in [s, T]$, where

    $$
    \tilde A(t, T) = \frac{B_t}{G_t} E_{Q^*}(\int_t^{T \wedge \tau} B_u^{-1} \, du \mid \mathcal{F}_t)
    $$

    is the value of one unit of premium paid until default or maturity.

These formulas reduce pricing to expectations under the reference information, as in the [hazard process](hazard-process-of-a-default-time.md) calculus, and they underlie the replication of defaultable claims by trading in credit default swaps when the reference filtration is Brownian.

## Depends on

- [Credit default swaps in a hazard process model](credit-default-swaps-in-a-hazard-process-model.md): defaultable claims, ex-dividend prices, the stylized swap and the market spread.
- [Hazard process of a default time](hazard-process-of-a-default-time.md): the conditional expectation formula that reduces $\mathbb{G}$-expectations to $\mathbb{F}$-expectations.

## Proof depends on

- Hazard process of a default time, linked under Depends on: part 1 of its theorem, the key formula for pre-default values (Proposition 2.1).
- The remaining steps use the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–3, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- Valuation of a recovery payment at default:

    $$
    E_{Q^*}(\int_{(t, T]} B_u^{-1} Z_u \, dH_u \mid \mathcal{G}_t) = \mathbf{1}_{\{t < \tau\}} G_t^{-1} E_{Q^*}(\int_t^T B_u^{-1} G_u Z_u \lambda_u \, du \mid \mathcal{F}_t)
    $$

    for $\mathbb{F}$-predictable $Z$ when $G$ has an absolutely continuous decreasing part (Bielecki–Rutkowski, used in Proposition 2.1).

- The analogous formula for a dividend stream paid before default, $\int_{(t, T]} B_u^{-1} (1 - H_u) \, dA_u$.

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, “Pricing and trading credit default swaps in a hazard process model”, *The Annals of Applied Probability* 18(6) (2008), 2495–2529, <https://doi.org/10.1214/00-AAP520>; the publisher's electronic reprint: <https://arxiv.org/abs/0901.2390v1>: Section 2.1 (Assumption 2.1 with (3)–(4), Definitions 2.1–2.3, Proposition 2.1, Definition 2.5 with (26), Corollary 2.3, Definition 2.6, the market spread representation and Proposition 2.3).
