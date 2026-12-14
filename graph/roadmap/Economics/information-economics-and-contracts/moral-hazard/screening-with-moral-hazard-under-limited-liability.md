# Screening with moral hazard under limited liability

This page fixes the model of Gottlieb and Moreira (2022) used by the pages on simple contracts.

A risk-neutral principal contracts with a risk-neutral agent of private type $\theta \in \Theta$, where $\Theta$ is a nonempty set. The agent chooses an effort $e$ from a nonempty compact metric space $E$. Output takes one of finitely many values $x_1 < \dots < x_N$, and a type-$\theta$ agent who exerts effort $e$ produces $x_i$ with probability $p^\theta_{e,i}$ and bears cost $c^\theta_e$. For each $\theta$, the maps $e \mapsto p^\theta_{e,i}$ ($i = 1, \dots, N$) and $e \mapsto c^\theta_e$ are continuous, and $\min_{e \in E} c^\theta_e \le 0$.

A *contract* is a vector $w \in \mathbb{R}^N$, with $w_i$ paid to the agent on output $x_i$. Under contract $w$ and effort $e$, type $\theta$ gets

$$
v^\theta_e(w) = \sum_{i=1}^N p^\theta_{e,i}\, w_i - c^\theta_e
$$

and the principal gets $u^\theta_e(w) = \sum_{i=1}^N p^\theta_{e,i}\,(x_i - w_i)$.

A *mechanism* $(w, e)$ assigns to each type $\theta$ a contract $w^\theta$ and an effort $e(\theta) \in E$, subject to *limited liability*, $w^\theta_i \ge 0$ for all $\theta$ and $i$, and *incentive compatibility*:

$$
v^\theta_{e(\theta)}(w^\theta) \ \ge\ v^\theta_{\hat e}(w^{\hat\theta}) \quad \text{for all } \theta, \hat\theta \in \Theta,\ \hat e \in E .
$$

Participation then holds automatically: under the nonnegative contract $w^\theta$ a least-costly effort gives type $\theta$ at least $-\min_e c^\theta_e \ge 0$, and incentive compatibility (with $\hat\theta = \theta$) gives $v^\theta_{e(\theta)}(w^\theta)$ at least that. The mechanism *offers a single contract* $w$ if $w^\theta = w$ for every $\theta$, and is *bounded* if $\sup_{\theta, i} w^\theta_i < \infty$.

The family $(p^\theta_e)$ satisfies *multiplicative separability* (MS) if there are functions $h$ on $\{x_1, \dots, x_N\}$ and $I : E \times \Theta \to \mathbb{R}$ with

$$
p^\theta_{e,i} - p^\theta_{\tilde e,i} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h(x_i) \quad \text{for all } e, \tilde e \in E,\ \theta \in \Theta,\ i .
$$

Write $h_i = h(x_i)$ and $H(w) = \sum_i h_i w_i$. Under MS, a switch from effort $\tilde e$ to $e$ under a fixed contract $w$ changes type $\theta$'s payoff by

$$
-[I(e,\theta) - I(\tilde e,\theta)]\, H(w) + c^\theta_{\tilde e} - c^\theta_e
$$

and the principal's by $-[I(e,\theta) - I(\tilde e,\theta)] \sum_i h_i (x_i - w_i)$; both follow by substituting MS into $v$ and $u$.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the participation remark and the two effort-switch formulas follow from the definitions by the one-line substitutions shown above.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 2 (model, (IC), (IR), (LL)), Definition 1 (multiplicative separability) and equations (4)–(7). The source's Assumption 1 also makes $\Theta$ measurable, the maps jointly continuous in $(e, \theta)$ and the probabilities bounded away from zero; pages that need these assume them explicitly. Read in the published version (open access, CC BY-NC 4.0).
