# Natural-rate monetary policy game

The natural-rate monetary policy game is the one-shot interaction in which private agents fix inflation expectations rationally, a supply shock occurs, and a policymaker who dislikes inflation and wants output above its natural level then chooses inflation.

**Setting.** Fix natural output $y^n\in\mathbb{R}$, a supply slope $a>0$, an output-target gap $k>0$, a weight $\lambda>0$ on output, and a supply shock $\varepsilon$ with $\mathbb{E}\varepsilon=0$ and variance $\sigma^2\in[0,\infty)$. Inflation $\pi\in\mathbb{R}$ is controlled directly.

**Definition (Natural-rate policy game).** Private agents choose expected inflation $\pi^e\in\mathbb{R}$ knowing the law of $\varepsilon$ but not its realization; the policymaker observes $\varepsilon$ and chooses $\pi$. Output and social loss are

$$
y=y^n+a(\pi-\pi^e)+\varepsilon,\qquad L(\pi,y)=\frac{1}{2}\pi^2+\frac{\lambda}{2}\left(y-y^n-k\right)^2 .
$$

A *discretionary equilibrium* is a pair $(\pi^e,\pi(\cdot))$ such that $\pi(\varepsilon)$ minimizes $L$ given $(\pi^e,\varepsilon)$ for every $\varepsilon$, and $\pi^e=\mathbb{E}\,\pi(\varepsilon)$. A *commitment* (Ramsey) policy is a measurable rule $\pi(\cdot)$ announced before expectations are formed that minimizes $\mathbb{E}\,L$ subject to $\pi^e=\mathbb{E}\,\pi(\varepsilon)$. In the repeated game the stage game is played at $t=0,1,2,\dots$ with discount factor $\beta\in(0,1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert J. Barro and David B. Gordon, A positive theory of monetary policy in a natural rate model, Journal of Political Economy 91(4), 589-610, 1983: [doi:10.1086/261167](https://doi.org/10.1086/261167)
- Finn E. Kydland and Edward C. Prescott, Rules rather than discretion: the inconsistency of optimal plans, Journal of Political Economy 85(3), 473-491, 1977: [doi:10.1086/260580](https://doi.org/10.1086/260580)
