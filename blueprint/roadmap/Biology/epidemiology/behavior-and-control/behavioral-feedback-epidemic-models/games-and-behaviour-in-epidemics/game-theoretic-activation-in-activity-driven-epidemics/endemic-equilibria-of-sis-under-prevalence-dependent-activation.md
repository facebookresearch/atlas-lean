# Endemic equilibria of the SIS epidemic under prevalence-dependent activation

In the [activity-driven SIS model](degree-based-mean-field-threshold-of-the-activity-driven-sis-epidemic.md), suppose each node chooses whether to activate by comparing a unit activation benefit with an expected infection loss $L\beta d\, \bar x(k)$, where $\bar x(k) = \sum_{t} m_t x_t(k)$ is the publicly known prevalence. In the fully rational limit of the quantal response equilibrium, degree-$d$ susceptible nodes activate exactly when $\bar x(k) \le 1/(L\beta d)$, and infected nodes, whose activation cost $c > 1$ exceeds the benefit, stay inactive. The closed-loop DBMF dynamics are the variable-structure system

$$
x_d(k+1) = \begin{cases} (1-\delta) x_d(k), & \bar x(k) \in \big(\tfrac{1}{L\beta d}, 1\big], \\ (1-\delta) x_d(k) + (1 - x_d(k))\, \beta d \sum_{t} m_t x_t(k), & \bar x(k) \in \big[0, \tfrac{1}{L\beta d}\big]. \end{cases}
$$

**Homogeneous degree.** Let $\mathcal{D} = \{d\}$, $\beta, \delta \in (0,1]$, $\beta d \le 1$. If $\delta \ge \beta d$, then $0$ is the unique equilibrium and is asymptotically stable with domain of attraction $[0,1]$. If $\delta < \beta d$ and $x^*_d = 1 - \delta/(\beta d) \le 1/(L\beta d)$, then $0$ and $x^*_d$ are the only equilibria, and $x_d(k) \to x^*_d$ for every $x_d(0) \in (0,1]$. If $\delta < \beta d$ and $x^*_d > 1/(L\beta d)$, then for every $x_d(0) \in (0,1]$ the threshold $1/(L\beta d)$ acts as a sliding surface: $x_d(k)$ decreases while it exceeds $1/(L\beta d)$ and increases while it does not.

**Heterogeneous degrees.** Let $d_1 < \dots < d_p$, $\mathcal{D}_j = \{d_1,\dots,d_j\}$, and let $\bar x^{**}(\mathcal{D}_j)$ be the prevalence at the stable equilibrium of the always-active dynamics restricted to $\mathcal{D}_j$ (zero if $\delta \ge \beta\sum_{d \in \mathcal{D}_j} m_d d$). Assume $\beta, \delta \in (0,1]$ and $\beta d_p \le 1$.

1. If $\delta \ge \beta \sum_{d} d\, m_d$, the disease-free state is the unique equilibrium and is asymptotically stable with region of attraction $[0,1]^p$.
2. Otherwise, let $d_r$ be the largest degree with $\bar x^{**}(\mathcal{D}_r) \le 1/(L\beta d_r)$. A nonzero endemic equilibrium exists if and only if $d_r = d_p$, or $d_r < d_p$ and $\bar x^{**}(\mathcal{D}_r) \in \big(\tfrac{1}{L\beta d_{r+1}}, \tfrac{1}{L\beta d_r}\big]$. It is then $x^*_{d,cl} = x^*_d(\mathcal{D}_r)$ for $d \le d_r$ and $x^*_{d,cl} = 0$ for $d > d_r$.

## Remarks

The source's claims beyond the statement above. Hota, Sneh and Gupta, homogeneous-degree proposition (Proposition 4.6 of arXiv:2011.00445v2), items 2 and 3 (its mathematics typeset here): "if $\delta < \beta d$ and $x^*_d := 1 - \frac{\delta}{\beta d} \le \frac{1}{L\beta d}$, then there are two equilibrium points, $0$ and $x^*_d$; furthermore, $x^*_d$ is stable with domain of attraction $(0, 1]$", and "if $\delta < \beta d$ and $x^*_d > \frac{1}{L\beta d}$, then $\frac{1}{L\beta d}$ acts as a sliding surface for $x_d(k)$ for $x_d(0) \in (0, 1]$". The discussion after it adds that "$x_d(k)$ oscillates around the threshold $\frac{1}{L\beta d}$". The source defines no notion of stability, and its proof (Appendix A.3.1) shows convergence to $x^*_d$ from $(0,1]$ and, for item 3, monotonicity on each side of the threshold. Read as Lyapunov stability, as printed, the claim of item 2 fails when $x^*_d = \frac{1}{L\beta d}$ (see the Expansion).

## Depends on

- [Degree-based mean-field threshold of the activity-driven SIS epidemic](degree-based-mean-field-threshold-of-the-activity-driven-sis-epidemic.md)

## Expansion

When the prevalence exceeds a class's threshold, that class stops activating and its infections decay geometrically. High-degree classes have the lowest thresholds, so at equilibrium only the low-degree classes $\mathcal{D}_r$ remain active. A monotonicity lemma states that adding degree classes to the always-active system can only raise the endemic prevalence. This pins down $d_r$ as the largest class whose threshold is still compatible with its own induced prevalence. Self-protective deactivation therefore holds infection at the edge of the activation threshold instead of eliminating it (derived, not stated in the source).

Two consequences for a single degree class, derived here and not stated in the source. First, when $x^*_d = 1/(L\beta d)$ the endemic equilibrium attracts $(0,1]$ but is not Lyapunov stable: a state $x^*_d + \varepsilon$ just above the threshold is followed by $(1-\delta)(x^*_d + \varepsilon) \le x^*_d - \delta x^*_d + \varepsilon$, at distance at least $\delta x^*_d - \varepsilon$ from $x^*_d$, however small $\varepsilon > 0$ is. For instance $\beta = 1$, $d = 1$, $\delta = 1/2$ and $L = 2$ give $x^*_d = 1/(L\beta d) = 1/2$, and a start at $1/2 + \varepsilon$ is followed by $1/4 + \varepsilon/2$. When $x^*_d < 1/(L\beta d)$, the distance to $x^*_d$ does not increase on $[0, 1/(L\beta d)]$, by the computation in the source's proof, so $x^*_d$ is then Lyapunov stable. Second, when $x^*_d > 1/(L\beta d)$ the prevalence has no limit, so it is not pinned at the threshold. If $x_d(k)$ stayed at or below the threshold from some step on, it would follow the always-active dynamics and converge to $x^*_d$, which lies above the threshold; so it exceeds the threshold infinitely often, which rules out a limit below the threshold. A limit above the threshold is impossible, since there $x_d(k+1) = (1-\delta)x_d(k)$. A limit at the threshold is impossible too: each step from above the threshold is followed by $(1-\delta)x_d(k)$, and these values would tend to $(1-\delta)/(L\beta d)$, below the threshold. The prevalence therefore crosses the threshold infinitely often in both directions.

## Sources

- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", SIAM Journal on Control and Optimization 60 (2022), S92–S118, <https://doi.org/10.1137/20m1376923>. Published version of arXiv:2011.00445, cited next; locators there refer to the arXiv version.
- Ashish R. Hota, Tanya Sneh, Kavish Gupta, "Impacts of Game-Theoretic Activation on Epidemic Spread over Dynamical Networks", arXiv (2020). Section "A-SIS Epidemic under Game-Theoretic Activation", subsection "Analysis of Closed-Loop Dynamics": homogeneous-degree proposition, always-active SIS proposition, endemic monotonicity proposition and the main closed-loop theorem. <https://doi.org/10.48550/arXiv.2011.00445>
