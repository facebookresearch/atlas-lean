# First-order characterization of incentive compatibility under flexible effort

In the [flexible moral hazard problem](flexible-moral-hazard-problem.md), assume the cost is smooth, with Gateaux derivative $c_\mu$. For $\mu \in \mathcal{M}$ let $m^*(\mu) = \inf\{m : \min_{x \in X} c_\mu(x) + m \ge 0\}$, and for $m \ge m^*(\mu)$ let

$$
w_{\mu, m}(x) = u^{-1}\bigl(c_\mu(x) + m\bigr) .
$$

**Theorem.** A distribution $\mu$ is $w$-IC for a contract $w \in \mathcal{W}$ if and only if there are $m \ge m^*(\mu)$ and a Borel set $Y \subseteq X$ with $\mu(Y) = 1$ such that $w(x) = w_{\mu, m}(x)$ for $x \in Y$ and $w(x) \le w_{\mu, m}(x)$ for $x \notin Y$.

The agent's objective is concave and Gateaux differentiable in the chosen distribution, so $\mu$ is optimal exactly when it maximizes the linearized objective $\int (u \circ w - c_\mu)\, d\mu'$ over $\mu'$; that holds when $u \circ w - c_\mu$ attains its maximum $\mu$-almost everywhere, which is the displayed condition, and limited liability forces $m \ge m^*(\mu)$.

## Depends on

- [Flexible moral hazard problem](flexible-moral-hazard-problem.md)

## Proof depends on

No page beyond the model linked under Depends on. Necessity takes difference quotients along $\mu^* + \epsilon(\tilde\mu - \mu^*)$ and uses the Gateaux derivative; sufficiency uses that convexity of the cost makes these quotients decrease in $\epsilon$. Then a linear functional is maximized over all distributions exactly when its integrand attains its supremum almost surely, and limited liability bounds the constant.

## Sources

- G. Georgiadis, D. Ravid and B. Szentes, "Flexible moral hazard problems", *Econometrica* 92(2) (2024), 387–409, <https://doi.org/10.3982/ecta21383>: Lemma 1 (first-order condition for maximization over measures) and Proposition 2 with its proof. Read in the authors' accepted manuscript.
