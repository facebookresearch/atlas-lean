# Binmore-Rubinstein-Wolinsky noncooperative foundation of Nash bargaining

Binmore, Rubinstein and Wolinsky showed that the unique equilibrium of alternating-offers bargaining converges to a Nash bargaining solution as offers become frequent or breakdown becomes unlikely, and identified which disagreement point and weights apply.

**Setting.** The utility possibility set is $U=\{(u_1,u_2)\in\mathbb{R}^2_{\ge 0}:u_2\le\phi(u_1),\ 0\le u_1\le\bar u_1\}$, where $\phi$ is continuous, strictly decreasing and concave with $\phi(0)>0$ and $\phi(\bar u_1)=0$; perpetual disagreement yields the impasse point $(0,0)$. Players alternate proposals.

- Time-preference model: periods have length $\Delta>0$, and player $i$ discounts by $\delta_i=e^{-r_i\Delta}$ with $r_i>0$.
- Breakdown model: after each rejection negotiations break down with probability $p\in(0,1)$, giving payoffs $d=(d_1,d_2)\in U$ with $d_2<\phi(d_1)$, and there is no time preference.

**Theorem (Binmore, Rubinstein and Wolinsky 1986).** Each model has a unique subgame perfect equilibrium outcome from each proposer state: agreement is immediate at the corresponding equilibrium offer. This does not assert uniqueness of behavior at off-path offers where a responder is indifferent. As $\Delta\to 0$ in the time-preference model, both players' equilibrium proposals converge to the asymmetric Nash solution

$$
\arg\max_{u\in U}\ u_1^{\,r_2/(r_1+r_2)}\,u_2^{\,r_1/(r_1+r_2)},
$$

with disagreement point at the impasse point. As $p\to 0$ in the breakdown model, they converge to the symmetric Nash solution with disagreement point $d$, maximizing $(u_1-d_1)(u_2-d_2)$ over $u\in U$ with $u\ge d$.

**Conventions.** The more patient player (smaller $r_i$) receives more weight. Outside options that a player may take only by quitting do not act as the disagreement point in the time-preference model.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Rubinstein's characterization: equilibrium proposals $x^*,y^*$ on the Pareto frontier satisfy $y^*_1=\delta_1x^*_1$ and $x^*_2=\delta_2y^*_2$ (in the breakdown model, indifference with the lottery over breakdown).
- These equations make $x^*$ and $y^*$ have equal weighted Nash products; as $\Delta\to 0$ (or $p\to 0$) both points converge to the frontier point where the product is maximized.
- Concavity of $\phi$ ensures a unique maximizer and hence the stated limits.

## Sources

- Binmore, K., Rubinstein, A., and Wolinsky, A. (1986). The Nash bargaining solution in economic modelling. RAND Journal of Economics 17, 176-188. [doi:10.2307/2555382](https://doi.org/10.2307/2555382)
