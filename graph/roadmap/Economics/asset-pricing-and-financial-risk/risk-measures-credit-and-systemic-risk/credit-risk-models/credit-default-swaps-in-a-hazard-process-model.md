# Credit default swaps in a hazard process model

Let $(\Omega, \mathcal{G}, Q^*)$ be a probability space with a reference filtration $\mathbb{F} = (\mathcal{F}_t)_{t \ge 0}$ and a random time $\tau > 0$, the *default time*. Let $H_t = \mathbf{1}_{\{\tau \le t\}}$ and let $\mathbb{G} = (\mathcal{G}_t)$ be the full filtration, $\mathcal{G}_t = \mathcal{F}_t \vee \sigma(H_u : u \le t)$. A savings account $B_t = \exp(\int_0^t r_u \, du)$ with an $\mathbb{F}$-progressively measurable short rate $r$ is traded, and $Q^*$ is a probability under which the price process of any traded security that pays no coupons or dividends, discounted by $B$, is a $\mathbb{G}$-martingale.

*Survival process and intensity.* The *survival process* is $G_t = Q^*(\tau > t \mid \mathcal{F}_t)$. Assume that $G$ is positive and continuous and that its Doob–Meyer decomposition $G = \mu - \nu$ has an increasing part with $d\nu_t = \upsilon_t \, dt$ for an $\mathbb{F}$-progressively measurable process $\upsilon \ge 0$. The *default intensity* is then $\lambda_t = \upsilon_t / G_t$.

*Defaultable claims.* A *defaultable claim* $(X, A, Z, \tau)$ with maturity $T$ consists of a promised payoff $X$, an $\mathcal{F}_T$-measurable random variable paid at $T$ if $\tau > T$; a promised dividend stream $A$, an $\mathbb{F}$-adapted continuous process of finite variation with $A_0 = 0$, paid while $t < \tau$; and a recovery process $Z$, $\mathbb{F}$-predictable, paid at $\tau$ if $\tau \le T$. Its *dividend process* is

$$
D_t = X \mathbf{1}_{\{T < \tau\}} \mathbf{1}_{[T, \infty)}(t) + \int_{(0, t \wedge T]} (1 - H_u) \, dA_u + \int_{(0, t \wedge T]} Z_u \, dH_u ,
$$

and its *ex-dividend price* at $t \in [0, T]$ is

$$
S_t = B_t \, E_{Q^*}\Big( \int_{(t, T]} B_u^{-1} \, dD_u \;\Big|\; \mathcal{G}_t \Big),
$$

under the integrability assumptions $E_{Q^*} |B_T^{-1} X| < \infty$, $E_{Q^*} \int_{(0, T]} B_u^{-1} (1 - H_u) \, dV_u < \infty$ and $E_{Q^*} |B_{\tau \wedge T}^{-1} Z_{\tau \wedge T}| < \infty$, where $V_u$ is the total variation of $A$ on $[0, u]$. For the dividends it is not enough that $\int_{(0, T]} B_u^{-1} (1 - H_u) \, dA_u$ is integrable. Let $B = 1$, $T = 3$, $X = Z = 0$ and $\tau = 3 + \xi$ with $\xi$ exponential and independent of $\mathbb{F}$, and let $A$ move linearly from $0$ at time $1$ to an $\mathcal{F}_1$-measurable $Y$ with $E_{Q^*}|Y| = \infty$ at time $2$, and back to $0$ at time $3$. That integral is $0$, but the dividends after $t = 2$ add up to $-Y$, which has no expectation.

*Credit default swaps.* A *stylized credit default swap* with maturity $T$, protection payment $\delta$ (an $\mathbb{F}$-predictable process) and constant spread $\kappa$ is the defaultable claim $(0, A, Z, \tau)$ with $A_t = -\kappa t$ and $Z_t = \delta_t$: the protection buyer pays the spread continuously until default or maturity and receives $\delta_\tau$ at default if $\tau \le T$. Write $S_t(\kappa)$ for its ex-dividend price. Its dividend process splits into the *protection leg* $\int_{(0, t \wedge T]} \delta_u \, dH_u$ and $\kappa$ times the *premium leg* $-\int_{(0, t \wedge T]} (1 - H_u) \, du$, and the *market spread* $\kappa(s, T)$ at time $s \in [0, T]$ is the level of the spread at which the values at $s$ of the protection leg and of the premium payments $\kappa \int_{(s, T]} (1 - H_u) \, du$ are equal.

## Depends on

- [Hazard process of a default time](hazard-process-of-a-default-time.md): the default time, the full filtration and the survival process given the reference filtration.

## Proof depends on

- The page states definitions only; nothing on it needs a proof.

## Sources

- T. R. Bielecki, M. Jeanblanc and M. Rutkowski, “Pricing and trading credit default swaps in a hazard process model”, *The Annals of Applied Probability* 18(6) (2008), 2495–2529, <https://doi.org/10.1214/00-AAP520>; the publisher's electronic reprint: <https://arxiv.org/abs/0901.2390v1>: Section 2.1 (the filtrations, Assumption 2.1 with the survival process and intensity, Definitions 2.1–2.3 of a defaultable claim, its dividend process and ex-dividend price with the integrability assumptions after (5), where this page asks for the total variation of $A$ instead of the integral against $A$), Section 2.1.3 (Definition 2.5 of the stylized credit default swap with its dividend process (25)) and Definition 2.6 of the market spread.
