# Monopoly two-sided platform

A *monopoly two-sided platform* serves two groups of agents, $1$ and $2$. Given real parameters $\alpha_1, \alpha_2$
(the benefit an agent of one group obtains from each agent of the other group on the platform), per-agent costs
$f_1, f_2$, and increasing participation functions $\phi_1, \phi_2 \colon \mathbb{R} \to \mathbb{R}$, the platform offers
utilities $u_1, u_2 \in \mathbb{R}$ to the two groups; then $n_1 = \phi_1(u_1)$ agents of group $1$ and
$n_2 = \phi_2(u_2)$ agents of group $2$ join. An agent's utility is the benefit from the other group less the price it
pays, $u_1 = \alpha_1 n_2 - p_1$ and $u_2 = \alpha_2 n_1 - p_2$, so the utilities $(u_1, u_2)$ correspond to the
*implied prices*

$$p_1 = \alpha_1 \phi_2(u_2) - u_1, \qquad p_2 = \alpha_2 \phi_1(u_1) - u_2.$$

The platform's profit $n_1 (p_1 - f_1) + n_2 (p_2 - f_2)$ is, as a function of the utilities,

$$\pi(u_1, u_2) = \phi_1(u_1)\,\bigl[\alpha_1 \phi_2(u_2) - u_1 - f_1\bigr] + \phi_2(u_2)\,\bigl[\alpha_2 \phi_1(u_1) - u_2 - f_2\bigr].$$

A *profit-maximizing outcome* is a pair $(u_1, u_2) \in \mathbb{R}^2$ that maximizes $\pi$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Armstrong, "Competition in two-sided markets", *RAND Journal of Economics* 37(3):668–691, 2006, <https://doi.org/10.1111/j.1756-2171.2006.tb00037.x>, Section 3, equations (1) and (2), p. 672.
