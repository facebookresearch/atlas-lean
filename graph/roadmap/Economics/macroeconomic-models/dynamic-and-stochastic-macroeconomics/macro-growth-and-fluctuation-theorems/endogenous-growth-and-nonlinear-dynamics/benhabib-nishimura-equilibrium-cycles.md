# Benhabib-Nishimura competitive equilibrium cycles

In two-sector optimal growth, a capital-intensive consumption sector makes the optimal policy slope downward at the steady state; if the slope crosses minus one at an interior steady state as the discount factor varies, in the direction given by the sign of its derivative, the steady state loses stability through a flip bifurcation, and optimal period-two cycles appear.

**Setting.** A discrete-time two-sector economy has a consumption good and a capital good, each produced from capital and one unit of total labor by constant-returns technologies with strictly concave intensive production functions. Capital depreciates fully and the planner maximizes $\sum_{t\ge0}\beta^tc_t$. For $\beta$ in an interval $B\subseteq(0,1)$, assume a smooth family of interior fixed points $k^*_\beta$ and policies $h_\beta$ that are $C^3$ in the state near those points, with derivatives varying smoothly in the parameter. At a proposed flip require $h'''_{\beta_0}(k^*_{\beta_0})/6+(h''_{\beta_0}(k^*_{\beta_0})/2)^2\ne0$. The consumption good is capital intensive at the steady state if its capital-labor ratio exceeds that of the capital-good sector there.

**Theorem (Benhabib and Nishimura 1985).** If the consumption good is capital intensive at the steady state, then $h_\beta'(k^*_\beta)<0$. If moreover there is $\beta_0$ in the interior of $B$ with

$$
h_{\beta_0}'(k^*_{\beta_0})=-1,\qquad \frac{d}{d\beta}h_\beta'(k^*_\beta)\Big|_{\beta=\beta_0}\ne0,
$$

and the flip-bifurcation nondegeneracy coefficient is nonzero, then for every $\beta\ne\beta_0$ close to $\beta_0$ on one side of $\beta_0$ the optimal policy has a period-two cycle near $k^*_{\beta_0}$, so competitive equilibria with perfect foresight fluctuate with period two.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Express the reduced form $u(k,y)$ through the production possibility frontier and show the cross partial $u_{12}$ is negative exactly when the consumption good is capital intensive, by the Rybczynski and Stolper-Samuelson relations.
- Linearize the Euler equation: the characteristic roots are $\lambda$ and $1/(\beta\lambda)$ with $\lambda=h'(k^*)$, and $u_{12}<0$ forces the stable root to be negative.
- As $\beta$ varies, the stable root crosses $-1$ transversally at $\beta_0$; apply the flip-bifurcation theorem to the one-dimensional policy map.

## Sources

- [Benhabib and Nishimura, Competitive equilibrium cycles, Journal of Economic Theory 35 (1985)](https://doi.org/10.1016/0022-0531(85)90045-6)
