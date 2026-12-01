# Delegation sets, backward bias and forward bias

A principal and an agent must take a decision $y$ in a large compact interval $Y \subset \mathbb{R}$. The agent observes the state $\theta \in [0, 1]$; the principal holds a prior with distribution $F$ and absolutely continuous, strictly positive density $f$. Contingent transfers are impossible and the agent's participation is assured. After the source's normalization the principal's utility is $u_P(y, \theta) = -(y - y_P(\theta))^2$ with $y_P$ continuous, and the agent's is $v_A(y - y_A(\theta), \theta)$, where $v_A(\cdot, \theta)$ is single peaked and symmetric around $0$ and the agent's preferred decision is $y_A(\theta) = \alpha + \beta\theta$ with $\beta > 0$. (A general model with $u_P = -r(\theta)(y - y_P(\theta))^2$, $r$ continuously differentiable and positive, and $y_A$ continuously differentiable and strictly increasing reduces to this one by rescaling the density and the principal's preferred decisions.)

Without transfers, every deterministic mechanism amounts to a *delegation set*: a compact set $D \subseteq Y$ from which the agent, knowing $\theta$, picks a decision he likes best. Without delegation the principal takes her best uninformed decision $y_P^* = \mathbb{E}[y_P(\theta)]$; *delegation is valuable* if some delegation set with at least two decisions gives her a strictly higher expected utility.

Two measures of preference divergence govern the solution: the *backward bias*

$$
T(\theta) = F(\theta)\bigl[y_A(\theta) - \mathbb{E}[y_P(z) \mid z \le \theta]\bigr]
$$

and the *forward bias*

$$
S(\theta) = \bigl(1 - F(\theta)\bigr)\bigl[y_A(\theta) - \mathbb{E}[y_P(z) \mid z \ge \theta]\bigr] .
$$

The principal and the agent are *minimally aligned* if $T(\theta^*) > 0 > S(\theta^*)$ for some $\theta^* \in (0, 1)$, that is, $\mathbb{E}[y_P \mid z \le \theta^*] < y_A(\theta^*) < \mathbb{E}[y_P \mid z \ge \theta^*]$. *Threshold delegation* is optimal if an optimal delegation set is a single nondegenerate interval $[\underline y, \bar y]$ with $\underline y > \min y_A([0, 1])$ and $\bar y < \max y_A([0, 1])$.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- R. Alonso and N. Matouschek, "Optimal delegation", *Review of Economic Studies* 75(1) (2008), 259–293, <https://doi.org/10.1111/j.1467-937x.2007.00471.x>: Section 3 (model, transformations, equations (1) and (2)), Section 4 (delegation sets), Section 5.1 (minimal alignment) and Section 6.3 (interval and threshold delegation). Read in the authors' accepted manuscript, identified as such by the repository cover sheet.
