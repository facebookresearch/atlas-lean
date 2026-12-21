# Dynamic trading with predictable returns and quadratic trading costs

There are $S$ securities, traded at the times $t \in \mathbb Z$. The vector $r_{t+1} \in \mathbb R^S$ of price changes between $t$ and $t + 1$ in excess of the risk-free return, $r_{t+1} = p_{t+1} - (1 + r^f) p_t$, is

$$r_{t+1} = B f_t + u_{t+1},$$

where $f_t \in \mathbb R^K$ is a vector of return-predicting factors known to the investor at time $t$, $B$ is an $S \times K$ matrix of factor loadings, and $u_{t+1}$ is a zero-mean noise term with conditional variance $\operatorname{var}_t(u_{t+1}) = \Sigma$. The factors evolve by

$$f_{t+1} - f_t = -\Phi f_t + \varepsilon_{t+1},$$

with a $K \times K$ matrix $\Phi$ of mean-reversion coefficients and shocks $\varepsilon_{t+1}$ of conditional variance $\operatorname{var}_t(\varepsilon_{t+1}) = \Omega$. Here $E_t$ and $\operatorname{var}_t$ are the [conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) and conditional variance given the information at time $t$.

Trading $\Delta x_t = x_t - x_{t-1}$ shares costs

$$\mathrm{TC}(\Delta x_t) = \tfrac12\, \Delta x_t^\top \Lambda\, \Delta x_t,$$

where $\Lambda$ is a symmetric positive definite $S \times S$ matrix. The investor enters time $0$ with a given position $x_{-1} \in \mathbb R^S$, so that $\Delta x_0 = x_0 - x_{-1}$, and chooses a dynamic trading strategy $(x_0, x_1, \dots)$ of positions $x_t \in \mathbb R^S$ to maximize the present value of expected excess returns penalized for risk and trading costs,

$$\max_{x_0, x_1, \dots}\ E_0 \Bigl[\sum_{t \ge 0} \Bigl((1 - \rho)^{t+1} \bigl(x_t^\top r_{t+1} - \tfrac{\gamma}{2}\, x_t^\top \Sigma x_t\bigr) - \tfrac{(1 - \rho)^t}{2}\, \Delta x_t^\top \Lambda\, \Delta x_t\Bigr)\Bigr],$$

where $\rho \in (0, 1)$ is a discount rate and $\gamma$ is the risk-aversion coefficient. (The source writes the sum as $\sum_t$ over the times of the strategy $(x_0, x_1, \dots)$, and uses the position $x_{t-1}$ held on entering period $t$.) In the special case of trading costs proportional to risk, $\Lambda = \lambda \Sigma$ for a scalar $\lambda > 0$.

The source also assumes unspecified "standard conditions" on $\Phi$ that make $f$ stationary; they are not part of this definition.

## Depends on

- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- N. Gârleanu and L. H. Pedersen, "Dynamic trading with predictable returns and transaction costs", *The Journal of Finance* 68(6):2309–2340, 2013, <https://doi.org/10.1111/jofi.12080>: Section II ("Model and Solution"), equations (1)–(4), Assumption 1, and the description of the value function $V(x_{t-1}, f_t)$ before (5).
