# Costly cognition and hold-up in contract design

A buyer and a seller contract on a good. A common-knowledge design $A$ costs the seller $c$ to produce; with probability $1 - \rho$ it is appropriate and gives the buyer utility $v > c$. With probability $\rho \in (0, 1)$ an initially undescribed design $A'$ gives utility $v$ while $A$ gives only $v - \Delta$, with $\Delta > 0$; converting a delivered $A$ into $A'$ costs the seller an adjustment cost $a \in [0, \Delta)$, while specifying $A'$ at the contracting stage costs only $c$. Assume $v - c - \rho a > 0$. Renegotiation and the ex ante contract follow the generalized Nash bargaining solution with bargaining powers $\beta$ (buyer) and $\sigma$ (seller), $\beta + \sigma = 1$ and $\sigma > 0$ (the seller has positive bargaining power; for $\sigma = 0$ the theorem fails), the same ex ante and ex post; announcing $A'$ fully reveals that $A'$ is appropriate.

Only the buyer can think ahead (one-sided cognition): before contracting he chooses an unobserved intensity $b \in [0, 1)$ at cost $T_B(b)$ and, if $A'$ is the appropriate design, learns $A'$ with probability $b$ (and nothing otherwise). Here $T_B$ is smooth, increasing and convex on $[0, 1)$ with $T_B(0) = 0$, $T_B'(0) = 0$ and $T_B(b) \to +\infty$ as $b \to 1$, and

$$
T_B''(b) > \frac{\rho^2 (1 - \rho)\, \sigma \Delta}{(1 - \rho b)^2} \quad \text{for all } b \in [0, 1).
$$

Write $\hat\rho(b) = \rho(1 - b)/(1 - \rho b)$ for the posterior probability that $A$ is not appropriate after intensity $b$ and no discovery, $h = \sigma(\Delta - a)$ for the hold-up, and $\hat b$ for the socially efficient intensity, $T_B'(\hat b) = \rho a$.

**Theorem.** Consider a pure-strategy equilibrium in which the buyer, when he learns nothing, contracts on $A$, and let $b^*$ be his intensity.

1. The price of $A$ is $p(b^*) = c + \sigma\bigl(v - c - \hat\rho(b^*)\Delta\bigr)$, and $b^*$ is the unique solution in $(0, 1)$ of

$$
T_B'(b^*) = \rho a + \rho\Bigl[h - \frac{\rho(1 - b^*)}{1 - \rho b^*}\, \sigma \Delta\Bigr].
$$

2. Such an equilibrium exists if and only if, with $b' \in \arg\max_b \{-T_B(b) + \rho b \beta(v - c)\}$,

$$
\beta\bigl(v - c - \rho(1 - b^*) a\bigr) - T_B(b^*) \ \ge\ \rho b' \beta(v - c) - T_B(b').
$$

3. Cognition is excessive, $b^* > \hat b$, if and only if

$$
\frac{1 - \rho}{1 - \rho b^*}\, \Delta > a .
$$

In particular, with no adjustment cost ($a = 0$) the contract is always too complete: all cognition is spent avoiding the seller's hold-up, which is pure rent seeking.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- J. Tirole, "Cognition and incomplete contracts", *American Economic Review* 99(1) (2009), 265–294, <https://doi.org/10.1257/aer.99.1.265>: Section II (designs, renegotiation, transaction costs, Assumption 1) and Section II.A(a) (price (1), buyer's problem (2), first-order conditions (3)–(4) with uniqueness under Assumption 1, condition (5) for non-local deviations, and the excess-cognition condition (6) derived from $T_B'(b^*) = \rho(a - \Delta U_S)$). Read in the author's manuscript marked "Forthcoming, American Economic Review" (dated March 25, 2008).
