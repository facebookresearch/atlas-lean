# Monotone comparative statics of best responses

This page compares the best responses of two players in a social distancing game with a continuum of heterogeneous players. The two players face the same aggregates and differ in one parameter that combines vulnerability, sociability and initial susceptibility. It asks how their optimal exposures and socialization levels are ordered.

**Model.** Players form a continuum indexed by $i \in [0,1)$ with Lebesgue measure $\mu$. Player $i$'s probabilities of being susceptible, infected, removed or dead, $S_i, I_i, R_i, D_i$, evolve as

$$\dot S_i = -r u_i S_i I_f, \quad \dot I_i = r u_i S_i I_f - \alpha_i I_i, \quad \dot R_i = \bar\alpha_i I_i, \quad \dot D_i = (\alpha_i - \bar\alpha_i) I_i,$$

where $r > 0$, $\alpha_i > 0$ and $\bar\alpha_i$ are rate constants, $u_i(t) \in [u_m, u_M] \subseteq [0,1]$ is $i$'s socialization (time spent in public places), and $I_f(t) = \int I_i(t) u_i(t)\,\mu(di)$ is the density of infected people in public places. With mean action $\tilde u = \int u_i\,\mu(di)$, a positive constant $\kappa$ and $\bar u = \kappa + \tilde u$, player $i$ minimizes over a horizon $T$

$$J_i = G_i\Bigl(1 - S_i(0)\,e^{-r\int_0^T u_i I_f\,dt}\Bigr) - s_i\int_0^T u_i \bar u\,dt,$$

with vulnerability $G_i > 0$ and sociability $s_i > 0$.

**Assumptions.** Finitely many types (all parameters piecewise constant in $i$); decisions constant on $N$ intervals $[t_k, t_{k+1})$, $0 = t_0 < \dots < t_N = T$, with action $u^i_k$ on the $k$-th interval and action vector $u^i = (u^i_0, \dots, u^i_{N-1})$; measurable action profiles. Let $\bar u_k = \int_{t_k}^{t_{k+1}} \bar u\,dt$ and $I^f_k = \int_{t_k}^{t_{k+1}} I_f\,dt > 0$. Up to constants, $J_i$ is equivalent to the auxiliary cost

$$\tilde J_i(u^i) = -b_i \exp\Bigl(-r\sum_{k=0}^{N-1} u^i_k I^f_k\Bigr) - \sum_{k=0}^{N-1} u^i_k \bar u_k, \qquad b_i = \frac{S_i(0)\,G_i}{s_i}.$$

With

$$f(A) = \inf\Bigl\{-\sum_{k=0}^{N-1} u_k \bar u_k : \sum_{k=0}^{N-1} u_k I^f_k = A/r,\ u \in [u_m,u_M]^N\Bigr\},$$

the optimal exposure of a player with parameter $b$ is a minimizer $A$ of $-b\,e^{-A} + f(A)$, and the corresponding optimal action is a vector that attains the infimum in $f(A)$. For two players $i_1$ and $i_2$ with parameters $b_{i_1}$ and $b_{i_2}$, let $A_1$ and $A_2$ be their optimal exposures and $u^{i_1}$ and $u^{i_2}$ the corresponding optimal actions. The two actions are comparable coordinatewise when either $u^{i_2}_k \le u^{i_1}_k$ for all $k$ or $u^{i_1}_k \le u^{i_2}_k$ for all $k$.

**Proposition.** Proposition 2 (monotone comparative statics). If $b_{i_1} < b_{i_2}$ then the optimal exposures satisfy $A_1 \ge A_2$ and $u^{i_2}_k \le u^{i_1}_k$ for every $k$; if $b_{i_1} = b_{i_2}$ the two optimal actions are comparable coordinatewise.

## Expansion

Larger $b_i$ (more vulnerable, less sociable, or more likely still susceptible) raises the marginal value $b_i e^{-A}$ of lowering exposure and so shifts the optimal $A$ down, so such players socialize less in every period.

## Sources

- I. Kordonis, A.-R. Lagos, G. P. Papavassilopoulos, "Dynamic Games of Social Distancing During an Epidemic: Analysis of Asymmetric Solutions", Dynamic Games and Applications 12 (2022) 214–236, Proposition 2 (Section 3), <https://doi.org/10.1007/s13235-021-00403-1>, PMCID PMC8503885.
