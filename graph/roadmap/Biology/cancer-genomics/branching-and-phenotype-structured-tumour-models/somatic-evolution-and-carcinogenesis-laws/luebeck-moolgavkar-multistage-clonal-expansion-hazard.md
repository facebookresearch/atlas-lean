# Luebeck-Moolgavkar theorem on the hazard of multistage clonal expansion (MSCE) carcinogenesis

In the multistage clonal expansion model, rare pre-expansion mutations lead to initiated cells that expand clonally and convert to malignancy; the survival function has an exact nested Poisson form, and the hazard is a convolution formula to leading order in the pre-expansion rates.

Let $m \ge 1$ and $X \in \mathbb{N}$. Each of $X$ normal stem cells (stage $0$) and each cell of stage $j \in \{1, \dots, m-1\}$ produces, at Poisson rate $\mu_{j+1} > 0$, a daughter of stage $j + 1$ while remaining at stage $j$; cells of stages below $m$ neither divide nor die. Each stage-$m$ (initiated) cell founds an independent linear birth–death–mutation clone with birth rate $\alpha > 0$, death rate $\beta \ge 0$ and malignant-conversion rate $\mu > 0$; in the four-stage colorectal model of the source $m = 3$ (two pre-initiation events and the initiating event). Let $P$ solve $P' = \beta - (\alpha + \beta + \mu)P + \alpha P^2$, $P(0) = 1$, so $P(t)$ is the probability that a clone started at time $0$ has no malignant cell by time $t$; let $f = -P'$, and let $s_0 \in [0, 1)$ be the smaller root of $\alpha s^2 - (\alpha + \beta + \mu)s + \beta = 0$ ($s_0 = 0$ exactly when $\beta = 0$).

**Theorem (Luebeck–Moolgavkar 2002).** Under the hypotheses above, with $q_m = P$ and $q_j(t) = \exp\left( -\mu_{j+1}\int_0^t (1 - q_{j+1}(r))\,dr \right)$ for $0 \le j < m$, the probability of no malignant cell by age $t$ and the hazard are

$$
S(t) = q_0(t)^X, \qquad h(t) = -\frac{S'(t)}{S(t)} = X\mu_1\left( 1 - q_1(t) \right) ,
$$

where $q_j(t)$ is the probability that one stage-$j$ cell present at time $0$ has no malignant descendant by time $t$. As $\max_j \mu_j \to 0$ with $\alpha, \beta, \mu$ fixed, uniformly for $t$ in compact intervals, $h(t) = X\mu_1\cdots\mu_m\int_0^t \frac{(t - s)^{m-1}}{(m-1)!}f(s)\,ds\,(1 + o(1))$. For $m = 1$ (two-stage model) this gives $h(t) \to X\mu_1(1 - s_0)$ as $t \to \infty$ at leading order; the leading-order and large-time limits are distinct regimes.

## Depends on

None.

## Proof depends on

- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multistage model with Poisson pre-expansion mutations and birth–death–mutation clones of initiated cells
2. Backward Riccati equation for a single clone and the nested Poisson thinning formula for the survival function
3. Exact hazard identity and its leading-order expansion in the pre-expansion mutation rates

## Sources

- [E. G. Luebeck and S. H. Moolgavkar, *Multistage carcinogenesis and the incidence of colorectal cancer*, Proc. Natl. Acad. Sci. USA 99 (2002), 15095-15100](https://doi.org/10.1073/pnas.222118199)
