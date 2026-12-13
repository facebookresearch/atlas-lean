# Relative-magnitude, smoothness and sign restrictions on differential trends

Write a difference in trends $\delta \in \mathbb{R}^{\underline T + \bar T}$, as in the [event-study decomposition](event-study-decomposition.md), as

$$
(\delta_{-\underline T}, \dots, \delta_{-1}, \delta_1, \dots, \delta_{\bar T})
$$

and put $\delta_0 = 0$ for the reference period. In each class below, an index ranges only over the periods $-\underline T, \dots, \bar T$ for which every coordinate named exists, and "$s < 0$" means $s \in \{-\underline T, \dots, -1\}$.

- **Relative magnitudes.** For $\bar M \ge 0$,

    $$
    \Delta^{\mathrm{RM}}(\bar M) = \{\delta : |\delta_{t+1} - \delta_t| \le \bar M \cdot \max_{s<0} |\delta_{s+1} - \delta_s| \text{ for all } t \ge 0\}:
    $$

    each post-treatment change between consecutive periods is at most $\bar M$ times the largest pre-treatment change.

- **Smoothness (second differences).** For $M \ge 0$,

    $$
    \Delta^{\mathrm{SD}}(M) = \{\delta : |(\delta_{t+1} - \delta_t) - (\delta_t - \delta_{t-1})| \le M \text{ for all } t\}.
    $$

    The class $\Delta^{\mathrm{SD}}(0)$ consists of the exactly linear differential trends $\delta_t = \gamma t$.

- **Smoothness relative to the pre-period.** For $\bar M \ge 0$ and $\underline T \ge 2$ (so that the maximum below is over a nonempty set),

    $$
    \begin{aligned}
    \Delta^{\mathrm{SDRM}}(\bar M) = \{\delta :\ & |(\delta_{t+1} - \delta_t) - (\delta_t - \delta_{t-1})| \\
    & \le \bar M \cdot \max_{s<0} |(\delta_{s+1} - \delta_s) - (\delta_s - \delta_{s-1})| \text{ for all } t \ge 0\}.
    \end{aligned}
    $$

- **Sign and monotonicity.** Positive post-treatment bias

    $$
    \Delta^{\mathrm{PB}} = \{\delta : \delta_t \ge 0 \text{ for all } t \ge 0\};
    $$

    increasing trends

    $$
    \Delta^{\mathrm{I}} = \{\delta : \delta_t \ge \delta_{t-1} \text{ for all } t\};
    $$

    monotone trends of unknown direction

    $$
    \Delta^{\mathrm{Mon}} = \Delta^{\mathrm{I}} \cup (-\Delta^{\mathrm{I}}).
    $$

In the three-period design ($\underline T = \bar T = 1$),

$$
\Delta^{\mathrm{RM}}(\bar M) = \{(\delta_{-1}, \delta_1) : |\delta_1| \le \bar M |\delta_{-1}|\},
$$

and $\Delta^{\mathrm{SD}}(M)$ requires $\delta_1 \in [-\delta_{-1} - M, -\delta_{-1} + M]$.

## Depends on

- [Event-study causal decomposition and its identified set](event-study-decomposition.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 2.4, subsections 2.4.1–2.4.6 (the classes $\Delta^{\mathrm{RM}}$, $\Delta^{\mathrm{SD}}$ in equation (8), $\Delta^{\mathrm{SDRM}}$, $\Delta^{\mathrm{PB}}$, $\Delta^{\mathrm{I}}$, $\Delta^{\mathrm{Mon}}$ and the three-period examples).
