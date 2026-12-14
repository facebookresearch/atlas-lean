# Azéma martingale and default-time classification

Consider the [default time under partial information](default-time-under-partial-information.md), with cash balance $X$, distress parameter $\alpha$, distress time $\tau_\alpha$, default time $\tau$, reflected process $Y$, market filtration $(\mathcal G_t)$ and probability measure $Q$. Set

$$
\bar g_t=\sup\{s\le t:Y_s=0\},
\qquad
M_t=E_Q[(2/\sqrt{\pi})Y_t\mid\mathcal G_t].
$$

**Theorem.** The process $M$ is [Azéma's martingale](azema-martingale-of-brownian-signs.md), with

$$
M_t=\operatorname{sign}(Y_t)\sqrt{2(t-\bar g_t)},
\qquad
d[M,M]_t=dt-M_{t-}\,dM_t.
$$

Writing $\Delta M_t=M_t-M_{t-}$,

$$
\tau=\inf\{t>0:\Delta M_t\ge\alpha\},
\qquad
\tau_\alpha=\inf\{t>0:M_{t-}\le-\alpha\}.
$$

The time $\tau$ is a jump time of $M$ and is [totally inaccessible](totally-inaccessible-stopping-time.md) in $(\mathcal G_t)$. The time $\tau_\alpha$ is predictable, and

$$
Q(\tau_\alpha<\tau)=1.
$$

## Depends on

- [Default time under partial information](default-time-under-partial-information.md)
- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Totally inaccessible stopping time](totally-inaccessible-stopping-time.md)

## Proof depends on

- [Azéma martingale of Brownian signs](azema-martingale-of-brownian-signs.md)
- [Totally inaccessible stopping time](totally-inaccessible-stopping-time.md)
- The Brownian reflection assertion for $Y$.
- Total inaccessibility of jump times of Azéma's martingale and predictability of the stated distress time, used in Çetin, Jarrow, Protter and Yıldırım, Section 3.

## Expansion

- Prove that the reflected process is a Brownian motion (strong Markov property).
- Establish total inaccessibility of the specified jump time of $M$.
- Establish predictability of the stated distress time.

## Sources

- U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, “Modeling credit risk with partial information”, *The Annals of Applied Probability* 14(3) (2004), 1167–1178, Sections 2 and 3, equations (3.1) and (3.2), and the stopping-time classifications preceding Theorem 3.1, DOI: 10.1214/105051604000000251.
