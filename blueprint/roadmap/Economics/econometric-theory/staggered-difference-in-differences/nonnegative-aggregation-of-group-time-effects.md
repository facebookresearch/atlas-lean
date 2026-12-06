# Convex aggregation of group-time treatment effects without cross-period contamination

Aggregating identified group-time effects $\operatorname{ATT}(g, t)$ with nonnegative, unit-sum weights eliminates the negative-weight sign-reversal pathology of static TWFE and restricts dynamic event-study averages solely to exact relative-period effects.

Let $\operatorname{ATT}(g, t)$ be the identified [group-time average treatment effects](callaway-santanna-group-time-att-identification.md) for all $g \in \mathcal{G}_{\mathrm{fin}} \subseteq \{2, \dots, T\}$ and $t \ge g$. For any collection of weights $\{v(g, t)\}$ satisfying $v(g, t) \ge 0$ and $\sum_{(g, t)} v(g, t) = 1$, define the summary estimand $\theta_v = \sum_{(g, t)} v(g, t) \operatorname{ATT}(g, t)$, and for any relative period $e \ge 0$ with $\mathbb{P}(G_i + e \le T) > 0$, define the dynamic event-study average

$$
\theta_{\mathrm{es}}(e) = \sum_{g \in \mathcal{G}_{\mathrm{fin}} :\, g + e \le T} \mathbb{P}\bigl(G_i = g \mid G_i + e \le T\bigr) \operatorname{ATT}(g, g + e).
$$

**Theorem (Callaway–Sant'Anna 2021; Sun–Abraham 2021).**

1. **Weakly causal sign preservation:** The aggregations use non-negative weights summing to one, and the overall summary $\theta^O_W$ of their Table 1, a cohort-size-weighted average of the $\operatorname{ATT}(g, t)$, cannot be negative when every $\operatorname{ATT}(g, t)$ is positive.
2. **Exact relative-period support:** For every $e \ge 0$ with $\mathbb{P}(G_i + e \le T) > 0$, $\theta_{\mathrm{es}}(e)$ is a convex combination exclusively of cohort-specific treatment effects $\operatorname{ATT}(g, g + e)$ at relative period $e$, with zero weight on any treatment effect $\operatorname{ATT}(g, g + e')$ from another relative period $e' \neq e$.

**Proof sketch.** Part 1 is an immediate consequence of $v(g, t) \ge 0$ and $\sum v(g, t) = 1$. Part 2 follows directly from the definition of $\theta_{\mathrm{es}}(e)$ together with exact identification of each $\operatorname{ATT}(g, g + e)$.

## Depends on

- [Callaway–Sant'Anna identification of group-time average treatment effects](callaway-santanna-group-time-att-identification.md)

## Proof depends on

- [Callaway–Sant'Anna identification of group-time average treatment effects](callaway-santanna-group-time-att-identification.md)

## Expansion

Derived here, not stated by the cited sources: every convex aggregation $\theta_v$ (including $\theta_{\mathrm{es}}(e)$ and cohort-size-weighted overall ATT) lies between $\min \operatorname{ATT}(g, t)$ and $\max \operatorname{ATT}(g, t)$, since $v(g, t) \ge 0$ and $\sum v(g, t) = 1$.

## Sources

- Brantly Callaway and Pedro H. C. Sant’Anna, "Difference-in-Differences with multiple time periods", *Journal of Econometrics* 225(2):200–230, 2021, [doi:10.1016/j.jeconom.2020.12.001](https://doi.org/10.1016/j.jeconom.2020.12.001), Section 3 (Table 1 and Equations (3.1)–(3.4), pp. 209–213).
- Liyang Sun and Sarah Abraham, "Estimating dynamic treatment effects in event studies with heterogeneous treatment effects", *Journal of Econometrics* 225(2):175–199, 2021, [doi:10.1016/j.jeconom.2020.09.006](https://doi.org/10.1016/j.jeconom.2020.09.006), Proposition 6 (pp. 184–186).
