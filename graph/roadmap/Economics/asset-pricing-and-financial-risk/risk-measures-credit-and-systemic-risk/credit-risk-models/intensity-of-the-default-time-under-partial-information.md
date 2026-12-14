# Intensity of the default time under partial information

Consider the [default time under partial information](default-time-under-partial-information.md), with reflected process $Y$, distress time $\tau_\alpha$, default time $\tau$, market filtration $(\mathcal G_t)$ and probability measure $Q$. Fix $A$ given by the [continuous-compensator theorem](continuous-compensator-of-the-default-indicator.md). Put $\bar g_t=\sup\{s\le t:Y_s=0\}$, and write $\bar g_{t-}$ for its left limit.

**Theorem.** The stopping time $\tau$ has a $(\mathcal G_t)$-intensity $\lambda$. Choose $\lambda_t=0$ for $0\le t\le\tau_\alpha$ and for $t>\tau$, and choose

$$
\lambda_t=\frac1{2(t-\bar g_{t-})},
\qquad \tau_\alpha<t\le\tau.
$$

The compensator satisfies

$$
A_t=\int_0^{t\wedge\tau}\lambda_s\,ds,
\qquad t\ge0.
$$

## Depends on

- [Default time under partial information](default-time-under-partial-information.md)
- [Continuous compensator of the default indicator](continuous-compensator-of-the-default-indicator.md)

## Proof depends on

- [Azéma martingale and default-time classification](azema-martingale-and-default-time-classification.md)
- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Continuous compensator of the default indicator](continuous-compensator-of-the-default-indicator.md)
- [Predictable representation by Azéma's martingale](predictable-representation-by-azema-martingale.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)

## Expansion

- Verify the integrability or localization hypotheses needed for predictable representation of the compensated default indicator in equation (3.3).
- Verify the hypotheses for optional sampling at $\tau_\alpha$.

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, Theorem 3.1 and its proof, equations (3.3)–(3.8), DOI: 10.1214/105051604000000251.
