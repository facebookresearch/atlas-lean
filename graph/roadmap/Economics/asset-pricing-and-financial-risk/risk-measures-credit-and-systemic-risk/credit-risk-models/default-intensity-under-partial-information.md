# Default intensity under partial information

Consider the [default time under partial information](default-time-under-partial-information.md): the cash balance $X$, the distress time $\tau_\alpha$, the default time $\tau$, the reflected process $Y$, the market filtration $(\mathcal{G}_t)$ and $\bar g_t = \sup\{ s \le t : Y_s = 0 \}$.

**Theorem.**

1. $M_t = E[(2/\sqrt{\pi}) Y_t \mid \mathcal{G}_t]$ is Azéma's martingale, $M_t = \operatorname{sign}(Y_t) \sqrt{2} \sqrt{t - \bar g_t}$, and it satisfies the structure equation $d[M, M]_t = dt - M_{t-} \, dM_t$. Moreover $\tau = \inf\{ t > 0 : \Delta M_t \ge \alpha \}$, so $\tau$ is a jump time of $M$ and totally inaccessible in $(\mathcal{G}_t)$, while $\tau_\alpha = \inf\{ t > 0 : M_{t-} \le -\alpha \}$ is predictable and $\tau_\alpha < \tau$ almost surely.
2. $\tau$ has a $(\mathcal{G}_t)$-intensity: the compensator of $\mathbf{1}_{\{t \ge \tau\}}$ is $\int_0^{t \wedge \tau} \lambda_s \, ds$ with

    $$
    \lambda_t = \mathbf{1}_{\{t > \tau_\alpha\}} \frac{1}{2 (t - \bar g_{t-})}, \qquad 0 \le t \le \tau .
    $$

So the market, seeing a coarsening of management's information, faces a reduced-form model: the default intensity is zero until the distress period exceeds $\alpha^2/2$ and then decreases with the length of time spent in distress.

## Depends on

- [Default time under partial information](default-time-under-partial-information.md): the model and the market filtration.
- [Totally inaccessible stopping time](totally-inaccessible-stopping-time.md)

## Proof depends on

- The proof uses the prerequisites listed under Expansion.
- [Classification of the default and distress times](azema-martingale-and-default-time-classification.md)
- [Intensity of the default time under partial information](intensity-of-the-default-time-under-partial-information.md)
- [Predictable representation by Azéma's martingale](predictable-representation-by-azema-martingale.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Continuous compensator of the default indicator](continuous-compensator-of-the-default-indicator.md)

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, <https://doi.org/10.1214/105051604000000251>; the publisher's electronic reprint (differing only in pagination and typographic detail): <https://arxiv.org/abs/math/0407060v1>: Section 2 (the structural model and default process), Section 3 (the market filtration, Azéma's martingale with (3.1) and (3.2), and Theorem 3.1).
