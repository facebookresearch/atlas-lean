# Interbank lending game and the systemic event

Let $W^0, W^1, \dots, W^N$ be independent standard Brownian motions, $W^0$ a common noise, and let $\rho \in [-1, 1]$. Let $X^1_0, \dots, X^N_0$ be i.i.d. random variables with mean zero, independent of the Brownian motions. The log-monetary reserves of $N$ banks lending to and borrowing from each other evolve by

$$
dX^i_t = \frac{a}{N} \sum_{j=1}^N (X^j_t - X^i_t) \, dt + \alpha^i_t \, dt + \sigma \big( \rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW^i_t \big), \qquad i = 1, \dots, N ,
$$

that is, with the empirical mean $\bar X_t = \frac{1}{N} \sum_{j=1}^N X^j_t$,

$$
dX^i_t = \big[ a (\bar X_t - X^i_t) + \alpha^i_t \big] dt + \sigma \big( \rho \, dW^0_t + \sqrt{1 - \rho^2} \, dW^i_t \big),
$$

where $\sigma > 0$, $a \ge 0$ is the rate of interbank lending and borrowing, and the control $\alpha^i_t$ is bank $i$'s rate of borrowing from ($\alpha^i_t > 0$) or lending to ($\alpha^i_t < 0$) a central bank.

*Costs.* Bank $i$ chooses $\alpha^i$ to minimize

$$
J^i(\alpha^1, \dots, \alpha^N) = E\Big[ \int_0^T f^i(X_t, \alpha^i_t) \, dt + g^i(X_T) \Big],
$$

with running cost $f^i(x, \alpha^i)$ $= \frac{1}{2} (\alpha^i)^2 - q \alpha^i (\bar x - x^i)$ $+ \frac{\epsilon}{2} (\bar x - x^i)^2$ and terminal cost $g^i(x) = \frac{c}{2} (\bar x - x^i)^2$, where $\bar x = \frac{1}{N} \sum_j x^j$, $q > 0$, $\epsilon > 0$, $c > 0$, and $q^2 \le \epsilon$. The parameter $q$ sets the incentive to borrow when below the average and lend when above it; the quadratic terms penalize departure from the average.

*Equilibria.* A *Nash equilibrium* is a profile $(\hat\alpha^1, \dots, \hat\alpha^N)$ of admissible controls such that for every $i$ and every admissible $\alpha^i$, $J^i(\hat\alpha^1, \dots, \hat\alpha^N)$ $\le J^i(\hat\alpha^1, \dots, \alpha^i, \dots, \hat\alpha^N)$. It is *open-loop* when the admissible controls are processes adapted to the initial values and the Brownian motions that satisfy the integrability condition of Section 3.1 of the source, and *closed-loop in Markovian feedback form* when they are of the form $\alpha^i_t = \phi^i(t, X_t)$ for deterministic functions $\phi^i$.

*Defaults and the systemic event.* For a default level $D < 0$, bank $i$ *defaults by time $T$* if $\min_{0 \le t \le T} X^i_t \le D$; a defaulted bank stays in the system until $T$. The *systemic event* is

$$
\Big\{ \min_{0 \le t \le T} \bar X_t \le D \Big\},
$$

the event that the average log-reserve reaches the default level, which corresponds to a large number of banks defaulting together.

## Depends on

- The definitions use only the notions introduced on this page.

## Proof depends on

- The page states definitions only; nothing on it needs a proof.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 1 (dynamics (1.1)–(1.2), costs (1.3)–(1.6) and the default level), Section 2.3 (the systemic event (2.5)) and Section 3 (open-loop and closed-loop Markovian Nash equilibria).
