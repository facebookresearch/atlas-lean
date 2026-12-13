# Explicit frictionless equilibrium price

In the [two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md), suppose $\beta^1 + \beta^2 \in H^2_{\mathrm{BMO}}$ and $|\mathcal S|$ has finite exponential moments of all orders, and let $P^\beta \sim P$ have density process $\mathcal E(-\int_0^\cdot \bar\gamma(\beta^1_t + \beta^2_t)\,dW_t)$. Then

$$S_t = -\frac{1}{2\bar\gamma s}\log E^\beta\big[e^{-2\bar\gamma s\mathcal S} \,\big|\, \mathcal F_t\big], \qquad t \in [0, T],$$

is the unique solution of

$$dS_t = \bar\gamma(s\sigma_t^2 + \sigma_t(\beta^1_t + \beta^2_t))\,dt + \sigma_t\,dW_t$$

$S_T = \mathcal S$, among continuous progressively measurable processes for which $\{e^{-2\bar\gamma sS_\tau} : \tau \text{ a stopping time}\}$ is uniformly $P^\beta$-integrable, and hence the unique frictionless Radner equilibrium in this class.

## Depends on

- [Two-agent mean–variance market with quadratic trading costs](two-agent-mean-variance-market-with-quadratic-trading-costs.md)

## Proof depends on

- [Frictionless mean–variance optimizer and equilibrium drift](frictionless-mean-variance-optimizer-and-equilibrium-drift.md)

## Proof route

By the equilibrium drift formula, frictionless equilibria are exactly the solutions of this quadratic BSDE whose optimizers are admissible. Under $P^\beta$ it becomes $dS_t = \bar\gamma s\sigma_t^2\,dt + \sigma_t\,dW^\beta_t$, and Itô's formula shows that $e^{-2\bar\gamma sS}$ is a local $P^\beta$-martingale; uniform integrability makes it a true martingale with terminal value $e^{-2\bar\gamma s\mathcal S}$, which gives the explicit formula and uniqueness.

## Sources

- M. Herdegen, J. Muhle-Karbe and D. Possamaï, "Equilibrium asset pricing with transaction costs", *Finance and Stochastics* 25(2):231–275, 2021, <https://doi.org/10.1007/s00780-021-00449-4>, read from arXiv:1901.10989v4, whose arXiv comment states that it is forthcoming in the journal: Section 4.1, (4.1)–(4.4), Assumption 4.2 and Proposition 4.3.
