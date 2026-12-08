# Stag Hunt fixation of full cooperation

This page concerns the Stag Hunt case of the multilevel replicator dynamics, in which within-group dynamics are bistable between all-cooperator and all-defector groups. It asks what the long-time distribution of groups is under between-group competition of any strength.

**Model.** Groups play a symmetric two-strategy game with payoffs $R$ (C vs C), $S$ (C vs D), $T$ (D vs C), $P$ (D vs D). In a group with cooperator fraction $x$, set

$$\alpha = R - S - T + P, \quad \beta = S - P, \quad \gamma = S + T - 2P, \qquad \pi_C(x) - \pi_D(x) = \beta + \alpha x, \quad G(x) = P + \gamma x + \alpha x^2,$$

where $\pi_C(x)$ and $\pi_D(x)$ are the average payoffs of a cooperator and of a defector in the group, and $G$ is the average payoff of the group. In the limit of infinitely many infinitely large groups (nested Moran processes, within-group selection strength $w_I$, between-group strength $w_G$ and timescale $\Lambda$), the density $f(t,x)$ of group compositions solves the *two-level replicator equation*

$$\partial_t f = -\partial_x\big[x(1-x)(\beta + \alpha x)\,f\big] + \lambda f\Big[G(x) - \int_0^1 G(y)f(t,y)\,dy\Big], \qquad \lambda = \frac{w_G\Lambda}{w_I}.$$

**Stag Hunt.** The Stag Hunt has $R>T>P>S$, so $\beta<0<\alpha$. Within groups the all-cooperator and all-defector compositions are both stable, and $x = |\beta|/\alpha$ is an unstable equilibrium.

**Terms.** The initial density *puts mass arbitrarily close to* $x=1$ if $\int_z^1 f(0,y)\,dy > 0$ for every $z<1$. $f(t,\cdot) \rightharpoonup \delta_1$ means that, as $t \to \infty$, the measures $f(t,x)\,dx$ converge weakly to the point mass $\delta_1$ at $x=1$.

**Proposition.** In the Stag Hunt, if the initial density puts mass arbitrarily close to $x=1$, then for every $\lambda>0$, $f(t,\cdot) \rightharpoonup \delta_1$: any between-group competition selects full cooperation.

## Sources

- Daniel B. Cooney, "Analysis of Multilevel Replicator Dynamics for General Two-Strategy Social Dilemmas", arXiv:1910.06020 (2019), Proposition 6.1, <https://doi.org/10.48550/arXiv.1910.06020>.
