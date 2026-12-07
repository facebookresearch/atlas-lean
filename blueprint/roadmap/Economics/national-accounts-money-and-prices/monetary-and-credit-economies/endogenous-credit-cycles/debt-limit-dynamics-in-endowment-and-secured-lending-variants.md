# Debt-limit dynamics in endowment and secured-lending variants

Two variants of the [credit economy with limited commitment](credit-economy-with-limited-commitment.md) keep its timing, its matching of a
type 1 borrower with a type 2 lender each period, and its punishment: a borrower who reneges loses access to future credit with probability
$\pi \in [0, 1]$. As in that model, let $h(\phi)$ give the first-subperiod transfer that goes with the second-subperiod repayment $\phi$ under the
lender's condition, and let $(x^*, y^*)$ be the unconstrained contract.

**Endowment economy.** Type 1 is endowed with one unit of a good in the second subperiod and type 2 with one unit in the first; there is no
production. If type 1 receives $x$ in the first subperiod and gives $y$ in the second, $U^1 = u(x) + v(1 - y)$ and $U^2 = u(1 - x) + v(y)$, with
$u, v$ continuous and strictly increasing. Repaying $y$ costs type 1 $v(1) - v(1 - y)$ relative to reneging, so with $V^1_{t+1}$ the
continuation value of a type 1 agent in good standing, the repayment constraint is

$$v(1) - v(1 - y_t) \le \phi_t := \beta\pi V^1_{t+1},\qquad\text{equivalently}\qquad y_t \le g(\phi_t) := 1 - v^{-1}[v(1) - \phi_t]$$

for $0 \le \phi_t \le v(1) - v(0)$. With $V^1_t = U^1(x_t, y_t) + \beta V^1_{t+1}$, the debt limits satisfy

$$\phi_{t-1} = f(\phi_t) = \begin{cases}\beta\pi\,u\bigl(h(g(\phi_t))\bigr) + \beta\pi\,v\bigl(1 - g(\phi_t)\bigr) + \beta\phi_t & \text{if } g(\phi_t) < y^*,\\ \beta\pi\,u(x^*) + \beta\pi\,v(1 - y^*) + \beta\phi_t & \text{otherwise.}\end{cases}$$

If $v$ is differentiable with $v' > 0$, then $g'(\phi) = 1/v'(1 - g(\phi))$, so $g'$ at the point where $g(\phi) = y^*$ is $1/v'(1 - y^*)$.

**Secured lending.** In the first subperiod type 1 is endowed with $C \ge 0$ units of a good only he values, and type 2 with $K$ units of a good
that both can consume or that type 1 can use as capital in the technology $F$; goods and capital fully depreciate. Type 1 borrows $x$, promises
$y$, and pledges $C$ as collateral: repaying returns the collateral, while a borrower who reneges still delivers a fraction $1 - \lambda$ of the promise,
$\lambda \in (0, 1]$, keeps the rest, and forfeits the collateral. Type 1's payoff is $U^1 = F(x) - y + c - C$ (so autarky is normalized to zero) and type 2's is
$U^2(K - x, y)$. The repayment constraint

$$F(x_t) - y_t + \beta V^1_{t+1} \ge F(x_t) - (1 - \lambda)y_t - C + (1 - \pi)\beta V^1_{t+1}$$

is equivalent to

$$y_t \le \phi_t := \frac{C}{\lambda} + \frac{\beta\pi}{\lambda}V^1_{t+1},$$

and the debt limits satisfy

$$\phi_{t-1} = f(\phi_t) = \begin{cases}\frac{\beta\pi}{\lambda}\bigl(F(h(\phi_t)) - \phi_t\bigr) + \beta\phi_t + (1 - \beta)\frac{C}{\lambda} & \text{if } \phi_t < y^*,\\ \frac{\beta\pi}{\lambda}\bigl(F(x^*) - y^*\bigr) + \beta\phi_t + (1 - \beta)\frac{C}{\lambda} & \text{otherwise.}\end{cases}$$

Since $V^1_{t+1} \ge 0$ (autarky is normalized to zero), every equilibrium debt limit satisfies $\phi_t \ge C/\lambda$, so there is no equilibrium without credit when $C > 0$; with
$C = 0$ the map is that of the baseline model. If $\pi = 0$ the constraint is $y_t \le C/\lambda$ in every period: credit is purely secured and the debt
limit is constant.

*Derivation.* In the endowment economy, reneging keeps $v(1)$ instead of $v(1 - y_t)$ and loses future credit with probability $\pi$, so repaying is
optimal if $v(1 - y_t) + \beta V^1_{t+1} \ge v(1) + (1 - \pi)\beta V^1_{t+1}$, which is the first constraint; solving it for $y_t$ uses that $v$ is strictly
increasing and continuous. Then $\phi_{t-1} = \beta\pi V^1_t = \beta\pi U^1(x_t, y_t) + \beta\phi_t$, and the contract is $(h(g(\phi_t)), g(\phi_t))$ when the
constraint binds and $(x^*, y^*)$ otherwise. Differentiating $v(1 - g(\phi)) = v(1) - \phi$ gives $g'$. In the secured-lending variant the displayed
inequality simplifies to $\lambda y_t \le C + \beta\pi V^1_{t+1}$. Then $\phi_{t-1} = C/\lambda + (\beta\pi/\lambda)(U^1_t + \beta V^1_{t+1})$ with
$(\beta\pi/\lambda)V^1_{t+1} = \phi_t - C/\lambda$, and on repayment $c = C$, so $U^1_t = F(x_t) - y_t$. $\square$

The source derives these systems by the same steps as the baseline. Its further claims are not stated here: that all the baseline results hold in the endowment economy, and, by continuity, that the results on cycles continue to hold in the
secured-lending variant when $\pi > 0$ and $C$ is not too big. Those claims are held. The source also gives contractor and
wage-promise readings of the baseline model; they add no equations.

## Depends on

- [Credit economy with limited commitment](credit-economy-with-limited-commitment.md)

## Proof depends on

None.

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section IV, equations (23)–(25) and the surrounding text, printed pp.955–958.
