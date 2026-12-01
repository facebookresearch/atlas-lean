# Credit economy with limited commitment

Time is discrete with two subperiods and equal measures of two types. In the first subperiod type 2 produces a good $x$
for type 1, who invests and promises a return $y$ delivered to type 2 in the second subperiod. Period utilities are
$U^1(x, y)$ and $U^2(y, x)$, each strictly increasing in own consumption (the first argument) and strictly decreasing
in own production, concave, twice differentiable, with $U^j(0, 0) = 0$; and
$U^1(x, y + y') + \lambda y' \le U^1(x, y)$ for all $x, y, y' \ge 0$. Type 1 may divert the return and gain $\lambda y$; a
defaulter is caught with probability $\pi$ and then excluded from credit forever (autarky payoff $0$). With discount
factor $\beta \in (0, 1)$, values are $V^j_t = U^j(\cdot) + \beta V^j_{t+1}$, and repayment requires
$y_t \le \phi_t := (\beta\pi/\lambda)V^1_{t+1}$, so that $\phi_{t-1} = (\beta\pi/\lambda)U^1(x_t, y_t) + \beta\phi_t$.

Each period, agents trade short-term contracts in competitive markets at price $p_t$ ($y$ the numéraire): type 1
maximizes $U^1(x, y)$ subject to $p_t x = y$ and $y \le \phi_t$; type 2 maximizes $U^2(y, x)$ subject to $p_t x = y$. Let
$(x^*, y^*)$ solve $U^1_x x + U^1_y y = 0$ and $U^2_x x + U^2_y y = 0$ (equilibrium ignoring repayment), and let $h(\phi)$ solve
type 2's condition with $y = \phi$, so $x^* = h(y^*)$. The contract is $(x_t, y_t) = (h(\phi_t), \phi_t)$ if $\phi_t < y^*$ and
$(x^*, y^*)$ otherwise.

An *equilibrium* is a pair of nonnegative bounded sequences $(\phi_t)_{t\ge1}$ and $(x_t, y_t)_{t\ge1}$ with the contract rule
above and the debt-limit recursion; equivalently, a nonnegative bounded solution of

$$\phi_{t-1} = f(\phi_t) := \begin{cases}(\beta\pi/\lambda)\,U^1[h(\phi_t), \phi_t] + \beta\phi_t, & \phi_t < y^*,\\ (\beta\pi/\lambda)\,U^1(x^*, y^*) + \beta\phi_t, & \text{otherwise}.\end{cases}$$

A steady state is a fixed point $f(\phi) = \phi$; $\phi = 0$ is always one. Indeed $U^2$ is concave and strictly decreasing in own production, so
$U^2_x(0, x) < 0$ for $x > 0$, and type 2's condition at $y = 0$, $U^2_x(0, x)\,x = 0$, forces $x = 0$; thus $h(0) = 0$ and, as $x^* = h(y^*)$,
$f(0) = (\beta\pi/\lambda)U^1(0, 0) = 0$ (if $y^* = 0$ then $x^* = 0$ as well).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section II: equations (1)–(14), Definition 1 and footnote 6; Section III (definition of steady state).
