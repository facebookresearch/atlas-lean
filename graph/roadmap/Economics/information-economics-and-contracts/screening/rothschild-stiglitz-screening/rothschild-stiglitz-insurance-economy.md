# Rothschild–Stiglitz competitive insurance screening model

The Rothschild–Stiglitz insurance model analyzes competitive screening when risk-averse buyers privately know their accident probability and risk-neutral insurers simultaneously offer insurance contracts under free entry.

A **Rothschild–Stiglitz competitive insurance economy** consists of:

- initial wealth $W > 0$, potential accident loss $d \in (0, W)$, and a strictly increasing, strictly concave, continuously differentiable Bernoulli utility function $u : (0, \infty) \to \mathbb{R}$;
- two buyer risk types $i \in \{L, H\}$ with accident probabilities $0 < p_L < p_H < 1$ and high-risk population share $\lambda \in (0, 1)$, yielding average accident probability $\bar{p} = \lambda p_H + (1 - \lambda) p_L$;
- a contract space of pairs $\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}_+^2$ (premium $\alpha_1$ paid when no accident occurs, net indemnity $\alpha_2$ received when an accident occurs, giving state-contingent wealth $W_1 = W - \alpha_1 > 0$ and $W_2 = W - d + \alpha_2 > 0$, with no-insurance contract $(0, 0)$ always available);
- buyer expected utility $V_i(\alpha) = (1 - p_i) u(W - \alpha_1) + p_i u(W - d + \alpha_2)$ and insurer expected profit $\pi_i(\alpha) = (1 - p_i)\alpha_1 - p_i \alpha_2$ from selling $\alpha$ to type $i$.

Writing $\lambda_H = \lambda$ and $\lambda_L = 1 - \lambda$, a **Rothschild–Stiglitz competitive equilibrium** is a finite set of offered contracts $A$ together with a buyer choice assignment $(\alpha_L, \alpha_H) \in (A \cup \{(0, 0)\})^2$ such that:

1. **Buyer optimality:** $V_i(\alpha_i) = \max_{\alpha \in A \cup \{(0, 0)\}} V_i(\alpha)$ for each $i \in \{L, H\}$.
2. **Nonnegative equilibrium profit:** every contract $\alpha \in A$ earns nonnegative expected profit under the assignment $(\alpha_L, \alpha_H)$, meaning $\sum_{i : \alpha_i = \alpha} \lambda_i \pi_i(\alpha) \ge 0$.
3. **No strictly profitable entry:** there is no contract $\alpha' \notin A$ that earns strictly positive expected profit from the buyers who strictly prefer it to their assigned contract; that is, setting $I(\alpha') = \{i \in \{L, H\} : V_i(\alpha') > V_i(\alpha_i)\}$, whenever $I(\alpha')$ is nonempty, $\sum_{i \in I(\alpha')} \lambda_i \pi_i(\alpha') \le 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael Rothschild and Joseph Stiglitz, "Equilibrium in Competitive Insurance Markets: An Essay on the Economics of Imperfect Information", *The Quarterly Journal of Economics* 90(4):629–649, 1976, [doi:10.2307/1885326](https://doi.org/10.2307/1885326), Sections I.1–I.4 (pp. 630–633; footnote 6, p. 636 refers to Wilson for a rigorous formalization).
- Charles Wilson, "A Model of Insurance Markets with Incomplete Information", *Journal of Economic Theory* 16(2):167–207, 1977, [doi:10.1016/0022-0531(77)90004-7](https://doi.org/10.1016/0022-0531%2877%2990004-7), Section 3 (pp. 171–174, formal Nash equilibrium definition with buyer choices and strictly positive deviating profit).
- Pierre Picard, "Participating Insurance Contracts and the Rothschild-Stiglitz Equilibrium Puzzle", *The Geneva Risk and Insurance Review* 39(2):153–175, 2014, [doi:10.1057/grir.2014.9](https://doi.org/10.1057/grir.2014.9), Section 2 (Rothschild–Stiglitz equilibrium with nonnegative equilibrium profit and no strictly profitable entering contract).
