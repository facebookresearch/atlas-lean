# Event-study causal decomposition and its identified set

Fix integers $\underline T \ge 1$ and $\bar T \ge 1$, the numbers of pre-treatment and post-treatment periods. An *event-study parameter* is a vector $\beta \in \mathbb{R}^{\underline T + \bar T}$, written $\beta = (\beta_{\mathrm{pre}}, \beta_{\mathrm{post}})$ with

$$
\beta_{\mathrm{pre}} = (\beta_{-\underline T}, \dots, \beta_{-1}) \in \mathbb{R}^{\underline T}
$$

and

$$
\beta_{\mathrm{post}} = (\beta_1, \dots, \beta_{\bar T}) \in \mathbb{R}^{\bar T};
$$

period $0$ is the reference period and carries no coordinate.

The parameter satisfies the *causal decomposition* when

$$
\beta = \tau + \delta, \qquad \tau = (\tau_{\mathrm{pre}}, \tau_{\mathrm{post}}), \quad \delta = (\delta_{\mathrm{pre}}, \delta_{\mathrm{post}}), \qquad \tau_{\mathrm{pre}} = 0,
$$

with both vectors partitioned like $\beta$. Here $\tau_{\mathrm{post}}$ collects the causal effects in the post-treatment periods, $\tau_{\mathrm{pre}} = 0$ says that treatment has no effect before it starts (no anticipation), and $\delta$ is the difference in trends between treated and comparison units that would have occurred without treatment. The decomposition forces $\delta_{\mathrm{pre}} = \beta_{\mathrm{pre}}$; parallel trends is the assumption $\delta_{\mathrm{post}} = 0$, under which $\beta_{\mathrm{post}} = \tau_{\mathrm{post}}$.

The *target parameter* is $\theta = l^{\top} \tau_{\mathrm{post}}$ for a known vector $l \in \mathbb{R}^{\bar T}$; for instance $l = e_t$ gives the effect in period $t$, and $l = (1/\bar T, \dots, 1/\bar T)$ the average post-treatment effect.

A *trend restriction* is a set $\Delta \subseteq \mathbb{R}^{\underline T + \bar T}$ of admissible differences in trends. The *identified set* of $\theta$ at $\beta$ under $\Delta$ is

$$
\mathcal{S}(\beta, \Delta) = \Bigl\{ \theta \in \mathbb{R} : \text{there are } \delta \in \Delta \text{ and } \tau_{\mathrm{post}} \in \mathbb{R}^{\bar T} \text{ with } l^{\top}\tau_{\mathrm{post}} = \theta \text{ and } \beta = \delta + \begin{pmatrix} 0 \\ \tau_{\mathrm{post}} \end{pmatrix} \Bigr\}.
$$

Parallel trends is the restriction $\Delta = \{\delta : \delta_{\mathrm{post}} = 0\}$, under which $\mathcal{S}(\beta, \Delta) = \{l^{\top}\beta_{\mathrm{post}}\}$; the two-period case is [identification of the average effect on the treated by difference-in-differences](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/difference-in-differences/did-estimand-observed-eq-att-post.md).

In the canonical two-group difference-in-differences design, with integrable potential outcomes $Y_{it}(1), Y_{it}(0)$, observed outcomes $Y_{it} = D_i Y_{it}(1) + (1 - D_i) Y_{it}(0)$, a treated indicator $D_i$ with $0 < P(D_i = 1) < 1$, and no anticipation ($Y_{it}(1) = Y_{it}(0)$ for $t < 1$), the population difference-in-differences contrast

$$
\beta_s = E[Y_{is} - Y_{i0} \mid D_i = 1] - E[Y_{is} - Y_{i0} \mid D_i = 0]
$$

satisfies $\beta_s = \tau_{\mathrm{ATT},s} + \delta_s$, where $\tau_{\mathrm{ATT},s} = E[Y_{is}(1) - Y_{is}(0) \mid D_i = 1]$ and

$$
\delta_s = E[Y_{is}(0) - Y_{i0}(0) \mid D_i = 1] - E[Y_{is}(0) - Y_{i0}(0) \mid D_i = 0],
$$

which is an instance of the decomposition, with $\tau_{\mathrm{ATT},s} = 0$ for $s < 0$. Indeed, for treated units $Y_{is} = Y_{is}(1)$ and, by no anticipation at $t = 0$, $Y_{i0} = Y_{i0}(1) = Y_{i0}(0)$, while for untreated units $Y_{it} = Y_{it}(0)$; so

$$
\beta_s = E[Y_{is}(1) - Y_{i0}(0) \mid D_i = 1] - E[Y_{is}(0) - Y_{i0}(0) \mid D_i = 0],
$$

and adding and subtracting $E[Y_{is}(0) \mid D_i = 1]$ gives $\tau_{\mathrm{ATT},s} + \delta_s$. For $s < 0$, no anticipation gives $Y_{is}(1) = Y_{is}(0)$, so $\tau_{\mathrm{ATT},s} = 0$. (The source states the decomposition for the probability limit of the estimated coefficient, under mild regularity conditions; the page states it for the population contrast, where it is an identity.)

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof. The difference-in-differences example records the source's computation of the probability limit from its own definitions.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 2.1 (event-study coefficients), Section 2.2 with Assumption 1 (the causal decomposition) and the non-staggered example in 2.2.1, and Section 2.3 with equation (4) (the identified set).
