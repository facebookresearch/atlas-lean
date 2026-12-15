# The marginal externality damage of carbon is proportional to output

Consider the [multisector growth model with a carbon externality](multisector-growth-model-with-carbon-externality.md) under its assumptions 1–3: logarithmic utility, exponential damages $e^{-\gamma_t (S - \bar S)}$ and a linear carbon cycle with retention $1 - d_s$.

**Theorem.** If the solution of the planner's problem has a consumption–output ratio $C_t/Y_t$ that is constant in all states and at all times, then

$$
\Lambda^s_t = Y_t\, \mathbb{E}_t \sum_{j=0}^\infty \beta^j \gamma_{t+j} (1 - d_j).
$$

If moreover $\mathbb{E}_t[\gamma_{t+j}] = \bar\gamma_t$ for all $j$ and $1 - d_j = \varphi_L + (1 - \varphi_L)\varphi_0 (1 - \varphi)^j$ with $\varphi_L, \varphi_0, \varphi \in [0, 1]$ (the share remaining forever, the share of the rest remaining after the first period, and the decay rate of that remainder), then

$$
\frac{\Lambda^s_t}{Y_t} = \bar\gamma_t \left( \frac{\varphi_L}{1 - \beta} + \frac{(1 - \varphi_L)\varphi_0}{1 - (1 - \varphi)\beta} \right).
$$

Future output, consumption, technology and the future carbon stock drop out: damages are proportional to output while marginal utility is inversely proportional to it.

*Proof sketch.* Under the three assumptions, $\partial F_{0,t+j}/\partial S_{t+j} = -\gamma_{t+j} Y_{t+j}$ and $\partial S_{t+j}/\partial E_{it} = 1 - d_j$, and $U'(C_{t+j})/U'(C_t) = C_t/C_{t+j}$, so

$$
\Lambda^s_t = \mathbb{E}_t \sum_j \beta^j C_t (Y_{t+j}/C_{t+j}) \gamma_{t+j}(1 - d_j).
$$

With $C/Y$ constant, $C_t Y_{t+j}/C_{t+j} = Y_t$. The second formula sums the two geometric series.

## Depends on

- [Multisector growth model with a carbon externality](multisector-growth-model-with-carbon-externality.md)

## Proof depends on

None.

## Sources

- M. Golosov, J. Hassler, P. Krusell and A. Tsyvinski, "Optimal taxes on fossil fuel in general equilibrium", *Econometrica* 82(1):41–88, 2014, <https://doi.org/10.3982/ECTA10217>; this page follows the working paper (NBER Working Paper 17348, August 2011): equations (9)–(12) and Proposition 1. Its correspondence with the published article has not been assessed.
