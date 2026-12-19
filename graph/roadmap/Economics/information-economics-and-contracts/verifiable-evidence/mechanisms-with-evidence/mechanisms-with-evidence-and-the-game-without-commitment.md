# Mechanisms with evidence and the game without commitment

A principal chooses a lottery over a finite nonempty set $A$ of actions after hearing agents $i = 0, \dots, I-1$, where $I \ge 1$. Agent $i$'s type $t_i$ lies in a finite nonempty set $T_i$ and is drawn from a prior $\rho_i$ with full support, independently across agents. Agent $i$'s utility is $\bar u_i(a, t_i)$, and the principal's is $v(a, t) = u_0(a) + \sum_i\bar u_i(a, t_i)\bar v_i(t_i)$. The utilities have *simple type dependence* if $\bar u_i(a, t_i) = u_i(a)\beta_i(t_i)$ with $\beta_i(t_i) \ne 0$ for all $t_i$. Then, with $T_i^+ = \{t_i : \beta_i(t_i) > 0\}$, $T_i^- = T_i \setminus T_i^+$, $u_i(a, t_i) = u_i(a)$ on $T_i^+$ and $-u_i(a)$ on $T_i^-$, and $v_i(t_i) = \beta_i(t_i)\bar v_i(t_i)$, $v(a, t) = u_0(a) + \sum_i u_i(a)v_i(t_i)$. Utility is *type-independent* if moreover $T_i^- = \varnothing$ for all $i$.

Evidence is a map $E_i$ from $T_i$ to nonempty families of subsets of $T_i$, with $t_i \in e_i$ if and only if $e_i \in E_i(t_i)$ for every $e_i \in \mathcal E_i$ (defined below), and *normal*: $M_i(t_i) = \bigcap_{e_i \in E_i(t_i)}e_i \in E_i(t_i)$. Let $\mathcal E_i = \bigcup_{t_i}E_i(t_i)$ and $\mathcal E = \prod_i\mathcal E_i$. A *mechanism* is a map $P : T \times \mathcal E \to \Delta(A)$; it is *deterministic* if every $P(t, e)$ is degenerate. Write

$$
\tilde u_i(s_i, e_i, t_{-i}, e_{-i} \mid t_i, P) = \sum_a P(a \mid s_i, e_i, t_{-i}, e_{-i})u_i(a, t_i).
$$

The mechanism is *incentive compatible* if

$$
\mathbb{E}_{t_{-i}}\tilde u_i(t_i, M_i(t_i), t_{-i}, M_{-i}(t_{-i}) \mid t_i, P) \ge \mathbb{E}_{t_{-i}}\tilde u_i(s_i, e_i, t_{-i}, M_{-i}(t_{-i}) \mid t_i, P)
$$

for all $i$, $s_i, t_i \in T_i$ and $e_i \in E_i(t_i)$, and *robustly incentive compatible* if

$$
\tilde u_i(t_i, M_i(t_i), t_{-i}, e_{-i} \mid t_i, P) \ge \tilde u_i(s_i, e_i, t_{-i}, e_{-i} \mid t_i, P)
$$

for all $i$, $s_i, t_i$, $e_i \in E_i(t_i)$, $t_{-i}$ and $e_{-i} \in \mathcal E_{-i}$. It is *optimal* if it maximizes $\mathbb{E}_t\sum_a P(a \mid t, M(t))v(a, t)$ among incentive compatible mechanisms.

In the *game without commitment*, each agent $i$ chooses $\sigma_i : T_i \to \Delta(T_i \times \mathcal E_i)$ with $\sigma_i(s_i, e_i \mid t_i) > 0$ only if $e_i \in E_i(t_i)$, and the principal, observing all reports and evidence, chooses $\sigma_P : T \times \mathcal E \to \Delta(A)$, with beliefs given for each agent $i$ by $\mu_i : T_i \times \mathcal E_i \to \Delta(T_i)$, the principal's belief about $t$ after $(s, e)$ being the product $\prod_i \mu_i(\cdot \mid s_i, e_i)$. An *equilibrium* (perfect Bayesian equilibrium in the sense of Fudenberg and Tirole (1991) for games with observed actions and independent types, adapted to type-dependent sets of feasible actions) is a triple $(\sigma, \sigma_P, \mu)$ such that: every report $(s_i, e_i)$ with $\sigma_i(s_i, e_i \mid t_i) > 0$ maximizes $\sum_{t_{-i}}\prod_{j \ne i}\rho_j(t_j)\sum_{(s_{-i}, e_{-i})}\prod_{j \ne i}\sigma_j(s_j, e_j \mid t_j)\sum_a \sigma_P(a \mid s, e)\,u_i(a, t_i)$ over reports $(s_i', e_i')$ with $e_i' \in E_i(t_i)$; for every $(s, e)$ with $e \in \mathcal E$, every action in the support of $\sigma_P(\cdot \mid s, e)$ maximizes $\sum_t \prod_i \mu_i(t_i \mid s_i, e_i)\, v(a, t)$ over $a \in A$; for $e_i \in \mathcal E_i$, $\mu_i(\cdot \mid s_i, e_i)$ follows from $\rho_i$ and $\sigma_i$ by Bayes' rule whenever $\sum_{t_i}\rho_i(t_i)\,\sigma_i(s_i, e_i \mid t_i) > 0$; and $\mu_i(t_i \mid s_i, e_i) = 0$ whenever $e_i \in \mathcal E_i \setminus E_i(t_i)$. Such an equilibrium is *robust* if $\sigma_i(s_i, e_i \mid t_i) > 0$ implies that $(s_i, e_i)$ maximizes $\sum_a \sigma_P(a \mid s_i', e_i', s_{-i}, e_{-i})u_i(a, t_i)$ over $s_i' \in T_i$ and $e_i' \in E_i(t_i)$ for every $(s_{-i}, e_{-i}) \in T_{-i} \times \mathcal E_{-i}$. The *auxiliary game for agent $i$* is the two-player game in which type $t_i$ chooses $(s_i, e_i) \in T_i \times E_i(t_i)$, the principal then chooses $x$ in the interval $X = [\min_j\min_{t_j}v_j(t_j), \max_j\max_{t_j}v_j(t_j)]$, agent $i$ receives $x$ if $t_i \in T_i^+$ and $-x$ otherwise, and the principal receives $-(x - v_i(t_i))^2$. An *equilibrium* of it is a pair $(\sigma_i, X_i)$ of a strategy $\sigma_i$ of agent $i$ (with $\sigma_i(s_i, e_i \mid t_i) > 0$ only if $e_i \in E_i(t_i)$) and a map $X_i$ from reports to $X$ such that every report in the support of $\sigma_i(\cdot \mid t_i)$ maximizes agent $i$'s payoff from $X_i$ over reports $(s_i', e_i')$ with $e_i' \in E_i(t_i)$; $X_i(s_i, e_i)$ is the mean of $v_i$ under the posterior from $\rho_i$ and $\sigma_i$ whenever the report has positive probability; and, for a report with $e_i \in \mathcal E_i$ and probability zero, $X_i(s_i, e_i)$ is the mean of $v_i$ under some probability on $T_i$ supported on the types $t_i$ with $e_i \in E_i(t_i)$. Two of its equilibria $(\sigma_i, X_i)$ and $(\hat\sigma_i, \hat X_i)$ are *essentially equivalent* if every type puts the same probability on reports that lead to each $x \in X$ under both, and an equilibrium is *essentially unique* if every equilibrium is essentially equivalent to it.

## Sources

- E. Ben-Porath, E. Dekel and B. L. Lipman, "Mechanisms with evidence: commitment and robustness", *Econometrica* 87(2) (2019), 529–566, <https://doi.org/10.3982/ECTA14991>: Section 2 (the model, Sections 2.1–2.4, with perfect Bayesian equilibrium and robustness defined on p. 538) and the definition of essential equivalence in Section 3.1 (p. 540).
