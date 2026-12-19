# Staggered-adoption panel design and cohort parallel trends

A staggered-adoption panel design tracks units over $T \ge 2$ periods under irreversible binary treatment adoption at cohort-specific dates $G_i$, pairing no-anticipation with parallel-trends assumptions on untreated potential outcomes.

A **staggered-adoption panel design** consists of:

- a population of units $i$ observed over discrete periods $t \in \{1, \dots, T\}$ ($T \ge 2$) with irreversible binary treatment indicator $D_{it} \in \{0, 1\}$ ($D_{it} \le D_{i,t+1}$ and $D_{i1} = 0$), summarized by adoption cohort $G_i = \min\{t : D_{it} = 1\}$ taking values in $\mathcal{G} \subseteq \{2, \dots, T\} \cup \{\infty\}$ (where $G_i = \infty$ denotes never-treated units, assumed to have positive mass $\mathbb{P}(G_i = \infty) > 0$);
- potential outcomes $Y_{it}(g)$ for each cohort $g \in \mathcal{G}$ (with observed outcome $Y_{it} = Y_{it}(G_i)$), and **group-time average treatment effects**

    $$
    \operatorname{ATT}(g, t) = \mathbb{E}\bigl[Y_{it}(g) - Y_{it}(\infty) \mid G_i = g\bigr], \qquad t \ge g;
    $$

- **no anticipation:** $\mathbb{E}\bigl[Y_{it}(g) \mid G_i = g\bigr] = \mathbb{E}\bigl[Y_{it}(\infty) \mid G_i = g\bigr]$ for every $g \in \mathcal{G} \setminus \{\infty\}$ and every $t < g$ (Callaway and Sant'Anna's Assumption 3 with $\delta = 0$, without covariates);
- **parallel trends (never-treated comparison):** for every $g \in \mathcal{G} \setminus \{\infty\}$ and every $t \ge g$ (their Assumption 4 with $\delta = 0$, without covariates),

    $$
    \mathbb{E}\bigl[Y_{it}(\infty) - Y_{i,t-1}(\infty) \mid G_i = g\bigr] = \mathbb{E}\bigl[Y_{it}(\infty) - Y_{i,t-1}(\infty) \mid G_i = \infty\bigr].
    $$

## Depends on

None.

## Proof depends on

None.

## Sources

- Brantly Callaway and Pedro H. C. Sant’Anna, "Difference-in-Differences with multiple time periods", *Journal of Econometrics* 225(2):200–230, 2021, [doi:10.1016/j.jeconom.2020.12.001](https://doi.org/10.1016/j.jeconom.2020.12.001), Section 2 (Assumptions 1–4, pp. 202–206).
- Andrew Goodman-Bacon, "Difference-in-differences with variation in treatment timing", *Journal of Econometrics* 225(2):254–277, 2021, [doi:10.1016/j.jeconom.2021.03.014](https://doi.org/10.1016/j.jeconom.2021.03.014), Section 2 (pp. 255–257).
