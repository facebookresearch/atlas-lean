
# Matching economy with a bargaining set

The economy has finitely many states $s$, following a Markov chain with transition probabilities $\pi_{s, s'}$. In state $s$, labor productivity is $z_s$, and $x_s$ is the ratio of vacancies to unemployment. A searching worker finds a job with probability $\varphi(x_s)$, and a vacancy is filled with probability $\rho(x_s) = \varphi(x_s)/x_s$, where $\varphi$ is increasing and $\rho$ is decreasing. Jobs end with probability $\delta \in (0, 1)$, a searching worker receives $\lambda$, a vacancy costs $k > 0$ per period, and the discount factor is $\beta \in (0, 1)$.

Given a state-contingent wage $w_s$, the value $U_s$ of searching, the value $V_s$ of a job after the current wage, and the employer's value $J_s$ of a filled job satisfy

$$U_s = \lambda + \beta \sum_{s'} \pi_{s, s'} \bigl[ \varphi(x_s)(w_{s'} + V_{s'}) + (1 - \varphi(x_s))\, U_{s'} \bigr],$$

$$V_s = \beta \sum_{s'} \pi_{s, s'} \bigl[ (1 - \delta)(w_{s'} + V_{s'}) + \delta U_{s'} \bigr], \qquad J_s = z_s + \beta (1 - \delta) \sum_{s'} \pi_{s, s'} (J_{s'} - w_{s'}),$$

$$0 = -k + \beta \rho(x_s) \sum_{s'} \pi_{s, s'} (J_{s'} - w_{s'}).$$

The worker's reservation wage is $\underline w_s = U_s - V_s$, the employer's is $\bar w_s = J_s$, and the *bargaining set* is $B_s = [\underline w_s, \bar w_s]$. A wage rule $(w_s)$ is an *equilibrium* if these equations have a solution $(U, V, J, x)$ with $w_s \in B_s$ for every $s$. The *zero-wage job value* $\tilde J$ is the solution of

$$\tilde J_s = z_s + \beta (1 - \delta) \sum_{s'} \pi_{s, s'} \tilde J_{s'}.$$

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of finite Markov chains and equations; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- R. E. Hall, "Employment fluctuations with equilibrium wage stickiness", *American Economic Review* 95(1):50–65, 2005, <https://doi.org/10.1257/0002828053828482> (version read: the typeset journal article): Section I, the matching process, separations, the value equations (2)–(5), the reservation wages (6)–(8), the definition of an equilibrium wage rule, and (10).
