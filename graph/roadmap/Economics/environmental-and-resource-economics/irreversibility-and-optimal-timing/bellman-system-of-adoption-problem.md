# Bellman system of the adoption problem

In the model of the optimal timing of an
irreversible emission reduction, with cost shift $\theta$ in the social cost of the pollutant and
pollutant stock $M$, functions $W^N$ and $W^A$ of $(\theta, M)$ and a boundary $\theta^*(M)$ in the
cost shift solve the Bellman system of the adoption problem if $W^N$ solves the Bellman equation of
the no-adopt region, $W^A$ that of the adopt region, $W^A(0, M) = W^N(0, M) = 0$ and
$W^A(\theta, M) \to 0$ and $W^N(\theta, M) \to 0$ as $\theta \to 0^+$ for every $M$, and, for every
$M$, $\theta^*(M) > 0$ and

$$W^N(\theta^*(M), M) = W^A(\theta^*(M), M) - K, \qquad
W^N_\theta(\theta^*(M), M) = W^A_\theta(\theta^*(M), M), \qquad
W^N_M(\theta^*(M), M) = W^A_M(\theta^*(M), M),$$

where $K = k E_0$ is the sunk cost, with cost coefficient $k$ and emissions $E_0$ before adoption,
and the subscripts denote partial derivatives.

## Sources

- introduced here, for the Bellman system (31)–(37) of R. S. Pindyck, "Optimal timing problems in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697 (the version read: the published version on the author's site): Section 3 (pp. 1689–1690), which is stated there for the value functions of the stopping problem, each equation in its region, split at the free boundary $\theta^*(M)$ above which the policy is adopted, with derivatives continuous at $\theta^*(M)$; here both equations are required at every $\theta > 0$, a stronger, global form, and the boundary conditions (33) and (34) are required as limits as $\theta \to 0^+$ as well as values at $\theta = 0$.
