# Investment in relationship strength

In a regular [supply network with specific sourcing](supply-network-with-specific-sourcing.md) with $n \ge 2$, let $\mu_\tau$ be depth distributions with $\mu_\tau([\tau, \infty)) \ge 1 - 1/\tau$. Let $\kappa > 0$ be a productivity parameter and $C(x, \mu) = \kappa h(\rho(x, \mu))$, with $h$ the gross output of [supply network with specific sourcing](supply-network-with-specific-sourcing.md) (the source's Property A), and let $x_{\mathrm{crit}}$ be as in [reliability of deep supply networks](reliability-of-deep-supply-networks.md).

- *Planner.* A planner chooses a common strength $x \in [0, 1]$ to maximize $C(x, \mu) - c_P(x)$, where $c_P$ is continuously differentiable and weakly convex, with $c_P(0) = 0$, $c_P(x_{\mathrm{crit}}) > 0$, $c_P'(0) = 0$ and $c_P'(x) \to \infty$ as $x \to 1$.
- *Firms.* Each firm $(i, f)$ chooses its strength $x_{if} \in [\underline x, 1]$ at private cost $c(x_{if} - \underline x)$, before the network is realized. Assumption 1:
    - $\underline x < x_{\mathrm{crit}}$;
    - $c'$ is increasing, continuously differentiable and strictly convex, with $c(0) = 0$;
    - $c'(y) \to 0$ as $y \downarrow 0$ and $c'(y) \to \infty$ as $y \uparrow 1 - \underline x$.

    When all other firms choose $x$, a firm's expected profit is $\Pi_{if} = P(x_{if}; x, \mu)\,\kappa g(r) - c(x_{if} - \underline x)$, where

    $$P(x_{if}; x, \mu) = \mu(0) + (1 - \mu(0))\,E\bigl[(1 - (1 - x_{if}\tilde\rho(x, d-1))^n)^m\bigr]$$

    over $d \sim \mu$ conditional on $d \ge 1$. A *symmetric equilibrium* is an $x \ge \underline x$ at which $x_{if} = x$ maximizes $\Pi_{if}$. It is *undominated* if it maximizes social surplus net of investment among symmetric equilibria. Assumption 2: for every $x > x_{\mathrm{crit}}$ and all large $\tau$, $\Pi_{if}(\cdot\,; x, \mu_\tau)$ has a unique interior local maximum.

- *Fragility.* There is *equilibrium fragility* at $\kappa$ if for all $\eta, \epsilon > 0$ and all large $\tau$, $\rho(x^*_\tau(\kappa) - \epsilon, \mu_\tau) < \eta$, where $x^*_\tau(\kappa)$ is the equilibrium strength. Otherwise there is *equilibrium robustness*.

**Theorem.**

1. *(Planner, $m \ge 2$.)* There is $\kappa_{\mathrm{crit}} > 0$ such that, for all small enough $\epsilon > 0$ and all large enough $\tau$: for $\kappa < \kappa_{\mathrm{crit}}$ every planner's solution is at most $x_{\mathrm{crit}} - \epsilon$, has cost less than $\epsilon$ and yields reliability less than $\epsilon$; for $\kappa > \kappa_{\mathrm{crit}}$ every solution is at least $x_{\mathrm{crit}} + \epsilon$ and yields reliability at least $r_{\mathrm{crit}} + \epsilon$; for $\kappa = \kappa_{\mathrm{crit}}$ every solution lies outside $[x_{\mathrm{crit}} - \epsilon, x_{\mathrm{crit}} + \epsilon]$ and its reliability outside $[\epsilon, r_{\mathrm{crit}} + \epsilon]$.
2. *(Equilibrium, $m \ge 3$, Assumptions 1–2.)* There are thresholds $\underline\kappa < \bar\kappa$, depending only on $n$ and $m$, such that for every $\varepsilon > 0$ and all large $\tau$ there is a unique symmetric undominated equilibrium $x^*_\tau(\kappa)$, with:
    - $x^*_\tau(\kappa) = \underline x$ (no investment) for $\kappa < \underline\kappa$;
    - $|x^*_\tau(\kappa) - x_{\mathrm{crit}}| \le \varepsilon$ for $\kappa \in [\underline\kappa, \bar\kappa]$ (critical equilibria);
    - $x^*_\tau(\kappa) > x_{\mathrm{crit}}$ for $\kappa > \bar\kappa$.

    Moreover, $x^*_\tau$ is increasing on $\kappa > \bar\kappa$.

3. There is equilibrium fragility at every $\kappa \in [\underline\kappa, \bar\kappa]$ and equilibrium robustness at every $\kappa > \bar\kappa$.
4. Write $x^*_\tau(\kappa, \underline x)$ to show the baseline strength. If $\kappa' > \kappa$ and, for large enough $\tau$, $x^*_\tau(\kappa', \underline x) > x^*_\tau(\kappa, \underline x)$, then there is $\underline x' > \underline x$ with $x^*_\tau(\kappa', \underline x) = x^*_\tau(\kappa, \underline x')$.

## Depends on

- [Production equilibrium on a realized supply network](production-equilibrium-on-a-realized-supply-network.md)
- [Reliability of deep supply networks](reliability-of-deep-supply-networks.md)

## Proof depends on

- [Reliability of deep supply networks](reliability-of-deep-supply-networks.md)
- [Production equilibrium on a realized supply network](production-equilibrium-on-a-realized-supply-network.md)

## Proof sketch

A proof must:

- for part 1, use the jump of the limiting reliability at $x_{\mathrm{crit}}$ from [reliability of deep supply networks](reliability-of-deep-supply-networks.md). Near $x_{\mathrm{crit}}$ the marginal social benefit becomes unbounded as $\tau$ grows while the marginal cost stays bounded, so the planner never stops at $x_{\mathrm{crit}}$;
- for part 2, compute the marginal benefit of a deviation, show that the best response is single-peaked in the others' reliability (the source's Lemmas 9–13), and identify the regimes by comparing $\kappa$ with the marginal cost at $x_{\mathrm{crit}}$. Uniqueness among undominated equilibria uses the root count of the source's explicit first-order function, and $m \ge 3$ enters there;
- derive part 3 from part 2 and part 2 of [reliability of deep supply networks](reliability-of-deep-supply-networks.md);
- for part 4, use the monotonicity of the equilibrium in $\kappa$ and its continuity in the baseline $\underline x$ (the source's Appendix C.7).

## Sources

- M. Elliott, B. Golub and M. V. Leduc, "Supply network formation and fragility", *American Economic Review* 112(8):2701–2747, 2022, <https://doi.org/10.1257/aer.20210220>: Section 4.1, the planner's problem (4) and Proposition 2; Section 4.2, Assumption 1, equation (5) and Definition 1; Section 5, Assumption 2, Lemma 2, Theorem 1, Corollary 1, Definition 2 and Proposition 3; Appendix C. Locators are to the working paper printed October 9, 2020, with page numbers as printed. Pages 12–19 and 44–50.
