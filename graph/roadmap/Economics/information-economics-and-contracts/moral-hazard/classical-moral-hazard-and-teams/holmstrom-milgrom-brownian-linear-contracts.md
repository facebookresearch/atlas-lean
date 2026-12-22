# Holmström–Milgrom linear contracts under Brownian moral hazard

On the time interval $[0,1]$, an agent controls the drift of a one-dimensional output process

$$
dX_t=\mu_t\,dt+\sigma\,dB_t,\qquad X_0=0,
$$

where $B$ is a standard [Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) (the case $d=1$) and $\sigma\gt 0$. Assume the following.

- **Drift.** At each date the agent chooses the drift $\mu_t$ from a compact convex set $A\subset\mathbb{R}$ with nonempty interior, and the drift process is adapted to the observed path of $X$.

- **Effort cost.** The flow cost $c\colon A\to\mathbb{R}$ of effort is strictly convex and continuously differentiable.

- **Agent.** The agent has constant absolute risk aversion $r\gt 0$ over her wage net of her total cost of effort: a wage $w$ and a drift process $\mu$ give her utility $-\exp\bigl(-r\bigl(w-\int_0^1 c(\mu_t)\,dt\bigr)\bigr)$, and she accepts a contract only if her expected utility is at least that of a given reservation wage.

- **Principal.** The principal is risk neutral over $X_1-w$, or has constant absolute risk aversion over $X_1-w$.

- **Contracts.** A contract is a wage $w$ that is a measurable function of the whole path $(X_t)_{0\le t\le 1}$.

Under these assumptions, the optimal contract pays a wage that is an affine function of terminal output, $w=\alpha+\beta X_1$, and the agent's optimal response to it is a constant drift. The optimal slope and drift are those of the static problem in which the agent chooses a single drift $\mu$, output is normally distributed with mean $\mu$ and variance $\sigma^2$, and contracts are restricted to be affine in output. In particular, with a risk-neutral principal and an interior optimum, the optimal drift maximizes

$$
\mu-c(\mu)-\frac{r\sigma^2}{2}\,c'(\mu)^2,
$$

and the optimal slope is $\beta=c'(\mu)$. More generally, when output is a vector $X_t\in\mathbb{R}^d$ of accounts with $dX_t=\mu_t\,dt+\Sigma\,dB_t$ for a $d$-dimensional standard Brownian motion $B$ and a nonsingular matrix $\Sigma$, and the drift takes values in a compact convex set $A\subset\mathbb{R}^d$ with nonempty interior under the same assumptions, the optimal wage is affine in the vector $X_1$ of terminal account balances.

## Depends on

- [Multidimensional Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Girsanov change of measure for bounded drift](../../../../Probability/stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)

## Expansion

A proof must express the agent's choice of drift as a choice of probability measure on output paths, through a change of measure relative to the driftless process, and show that under exponential utility the agent's continuation problem after any history has the same form as at the start, so that the incentive constraints at every date reduce to a constraint on the local sensitivity of the agent's certainty equivalent to output. It must then show that the principal's optimum is attained by a contract that is affine in terminal output and induces a constant drift, and carry out the reduction to the static normal problem, including the certainty equivalent $\alpha+\beta\mu-c(\mu)-r\beta^2\sigma^2/2$ of an affine contract.

## Sources

- Bengt Holmström and Paul Milgrom, "Aggregation and Linearity in the Provision of Intertemporal Incentives", *Econometrica* 55(2):303–328, 1987, [doi:10.2307/1913238](https://doi.org/10.2307/1913238).
