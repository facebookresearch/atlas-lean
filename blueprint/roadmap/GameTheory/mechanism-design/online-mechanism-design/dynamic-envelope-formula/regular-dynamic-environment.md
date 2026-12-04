# Regular dynamic environment

Time is discrete, $t = 0, 1, \dots$, and there are $n \ge 1$ agents. In period $t$ agent $i$ observes a type $\theta_{it} \in \Theta_{it}$ $= (\underline\theta_{it}, \bar\theta_{it}) \subseteq \mathbb{R}$, with $-\infty \le \underline\theta_{it} \le \bar\theta_{it} \le +\infty$; an allocation $x_{it}$ in a measurable space $X_{it}$ and a payment $p_{it} \in \mathbb{R}$ follow, and the feasible allocation sequences form a set $X \subseteq \prod_t \prod_i X_{it}$. Agent $i$ observes his own allocations. His types follow kernels $F_{it}(\theta^{t-1}_i, x^{t-1}_i) \in \Delta(\Theta_{it})$ that depend only on his own past types and allocations, and the period-$t$ types of different agents are drawn independently. Agent $i$'s utility is $U_i(\theta, x) + \sum_{t \ge 0} \delta^t p_{it}$ with $U_i : \Theta \times X \to \mathbb{R}$ and a common $\delta \in (0,1]$. A choice rule is a pair of maps, allocations $\chi$ and transfers $\psi$, whose period-$t$ values depend only on the type history $\theta^t$; an allocation rule $\chi$ and the kernels generate a stochastic process $\lambda[\chi]$ over type sequences.

A *state representation* of agent $i$'s kernels consists of measurable spaces $E_{it}$, distributions $G_{it} \in \Delta(E_{it})$ and functions $z_{it}(\theta^{t-1}_i, x^{t-1}_i, \varepsilon_{it})$ distributed as $F_{it}(\theta^{t-1}_i, x^{t-1}_i)$ when $\varepsilon_{it} \sim G_{it}$; iterating them from a history $\theta^s_i$ gives functions $Z_{i,(s),t}(\theta^s_i, x^{t-1}_i, \varepsilon^t_i)$, with $Z_{i,(s),t} = \theta_{it}$ for $t \le s$. With $\|y\| = \sum_t \delta^t |y_t|$, the environment is *regular* if, for every agent $i$:

- (U-D) $U_i(\theta_i, \theta_{-i}, x)$ is differentiable in $\theta^t_i$ for every $t$, $x$ and $\theta$;
- (U-ELC) there is $A_i$ with $|U_i(\theta_i', \theta_{-i}, x) - U_i(\theta_i, \theta_{-i}, x)|$ $\le A_i \|\theta_i' - \theta_i\|$ for all $\theta_i, \theta_i'$ of finite norm and all $\theta_{-i}$, $x$;
- (F-BE) $\mathbb{E}_{\lambda[\chi]|\theta^t}[\|\tilde\theta_i\|] < \infty$ for every $t$, history $\theta^t$ and allocation rule $\chi$;
- (F-BIR) for some state representation there are functions $C_{i,(s)}$ with $\mathbb{E}[\|C_{i,(s)}(\tilde\varepsilon_i)\|] \le B_i$ for a constant $B_i$ independent of $s$, such that for all $t \ge s$ each $Z_{i,(s),t}$ is differentiable in $\theta_{is}$ with $|\partial Z_{i,(s),t}/\partial\theta_{is}|$ $\le C_{i,(s),t-s}(\varepsilon_i)$;
- (U-SPR) $U_i(\theta, x) = \sum_t \delta^t u_{it}(\theta^t, x^t)$ with $|u_{it}(\theta^t, x^t)| \le L_i|\theta_{it}| + M_{it}$ for constants $L_i$ and $(M_{it})_t$ of finite norm.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 2 (conventions, decisions, types, preferences, choice rules, state representation) and Section 2.1 (Conditions U-D, U-ELC, F-BE, F-BIR, U-SPR; Definition 1).
