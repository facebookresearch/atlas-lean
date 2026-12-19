# Intensity of the default time under partial information

Consider the [default time under partial information](default-time-under-partial-information.md), with reflected process $Y$, distress time $\tau_\alpha$, default time $\tau$, market [filtration](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal G_t)$ and [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $Q$. Fix $A$ given by the [continuous-compensator theorem](continuous-compensator-of-the-default-indicator.md). Put $\bar g_t=\sup\{s\le t:Y_s=0\}$, and write $\bar g_{t-}$ for its left limit.

A $(\mathcal G_t)$-intensity of a stopping time $\sigma$ is a nonnegative process $\lambda$ with locally integrable paths for which the [compensator](continuous-compensator-of-the-default-indicator.md) of $(\mathbf 1_{\{t\ge\sigma\}})_{t\ge0}$ is $\bigl(\int_0^{t\wedge\sigma}\lambda_s\,ds\bigr)_{t\ge0}$.

The [stopping time](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $\tau$ has a $(\mathcal G_t)$-intensity $\lambda$ with $\lambda_t=0$ for $0\le t\le\tau_\alpha$ and for $t>\tau$, and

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
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Classification of the default and distress times](azema-martingale-and-default-time-classification.md)
- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Continuous compensator of the default indicator](continuous-compensator-of-the-default-indicator.md)
- [Predictable representation by Azéma's martingale](predictable-representation-by-azema-martingale.md)

## Expansion

- Prove that, for every $T>0$, the process $(\mathbf 1_{\{t\ge\tau\}}-A_t)_{0\le t\le T}$ is a square-integrable $(\mathcal G_t)$-martingale (used without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, proof of Theorem 3.1).
- Prove that $H_{\sigma}=E_Q[H_{\rho}\mid\mathcal G_{\sigma}]$ almost surely for every right-continuous $(\mathcal G_t)$-martingale $H$ and all stopping times $\sigma\le\rho$ bounded by a constant (used without proof in Çetin, Jarrow, Protter and Yıldırım, 2004, arXiv:math/0407060v1, proof of Theorem 3.1).

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Section 3, Theorem 3.1 and its proof, equations (3.3)–(3.8), DOI: 10.1214/105051604000000251.
- arXiv:math/0407060v1 (2004), read; published as U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, Ann. Appl. Probab. 14 (2004), 1167–1178.
