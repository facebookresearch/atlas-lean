# Rothschild–Stiglitz competitive insurance screening model

The Rothschild–Stiglitz insurance model analyzes competitive screening when risk-averse buyers privately know their accident probability and risk-neutral insurers simultaneously offer insurance contracts under free entry.

A **Rothschild–Stiglitz competitive insurance economy** consists of:

- initial wealth $W > 0$, potential accident loss $d \in (0, W)$, and a strictly increasing, strictly concave, continuously differentiable Bernoulli utility function $u : (0, \infty) \to \mathbb{R}$;
- two buyer risk types $i \in \{L, H\}$ with accident probabilities $0 < p_L < p_H < 1$ and high-risk population share $\lambda \in (0, 1)$, yielding average accident probability $\bar{p} = \lambda p_H + (1 - \lambda) p_L$;
- a contract space of pairs $\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}_+^2$ (premium $\alpha_1$ paid when no accident occurs, net indemnity $\alpha_2$ received when an accident occurs, giving state-contingent wealth $W_1 = W - \alpha_1 > 0$ and $W_2 = W - d + \alpha_2 > 0$, with no-insurance contract $(0, 0)$ always available);
- buyer expected utility $V_i(\alpha) = (1 - p_i) u(W - \alpha_1) + p_i u(W - d + \alpha_2)$ and insurer expected profit $\pi_i(\alpha) = (1 - p_i)\alpha_1 - p_i \alpha_2$ from selling $\alpha$ to type $i$.

Each buyer chooses a utility-maximizing contract from $A \cup \{(0, 0)\}$ (under the standard convention that an indifferent buyer selects the contract designed for their type). A finite set of contracts $A$ is a **Rothschild–Stiglitz competitive equilibrium** if (1) every contract in $A$ earns nonnegative expected profit given optimal buyer self-selection, and (2) no additional contract outside $A$ earns strictly positive expected profit when added to $A$ (note that Rothschild–Stiglitz p. 633 states condition (2) with nonnegative profit).

## Depends on

- [Final wealth under a fairly priced insurance contract](../../choice-and-utility/full-insurance-at-actuarially-fair-prices/insured-wealth.md)

## Proof depends on

None.

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Sections I.1–I.4 (pp. 630–633).
