# Competitive paths and the Hartwick investment rule

In the general capital model of Dixit, Hammond and Hoel as used by Asheim, Buchholz and Withagen, a path specifies at each time $t \ge 0$ a finite-dimensional vector of consumption flows $c(t)$, a vector of capital stocks $k(t)$ (man-made, natural and knowledge capital) and investment flows $\dot k(t)$. Technology is a time-independent set $F$, assumed closed and convex, with $c \ge 0$ and $k \ge 0$ for $(c, k, \dot k) \in F$ and free disposal of investment: $(c, k, \dot k) \in F$ and $\dot k' \le \dot k$ imply $(c, k, \dot k') \in F$. Paths are taken to be differentiable in time as far as the arguments below require ($\dot c$, $\dot q$ and $\ddot k$ exist); these premises are added on this page. A path is *feasible* from $k_0$ if $k(0) = k_0$ and $(c(t), k(t), \dot k(t)) \in F$ for all $t$. Population is constant, each generation lives for an instant, and utility $u(c)$ is strictly increasing, concave and differentiable; write $u(t) = u(c(t))$.

Prices are present-value prices: $p(t)$ for consumption flows and $q(t)$ for investment flows, so $-\dot q(t)$ is the rental price of capital. Given $T > 0$, a feasible path is *competitive during $(0, T)$* at discount factors $\mu(t) > 0$ and prices $(p(t), q(t)) \ge 0$ if for every $t \in (0, T)$

1. $c(t)$ maximizes $\mu(t) u(c) - p(t) c$ (Definition 1 in the source does not specify the domain of this maximization), and
2. $(c(t), k(t), \dot k(t))$ maximizes $p(t) c + q(t) \dot k + \dot q(t) k$ over $(c, k, \dot k) \in F$.

Along such a path the *value of net investment* (genuine saving) is $q(t)\dot k(t)$. The *Hartwick investment rule* is followed on $(0, T)$ if the path is competitive during $(0, T)$ and $q(t) \dot k(t) = 0$ for all $t \in (0, T)$; the *generalized Hartwick investment rule* is followed if instead $q(t) \dot k(t)$ is constant on $(0, T)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts", *Environmental and Resource Economics* 25(2):129–150, 2003, <https://doi.org/10.1023/A:1023909217989>, publisher's version read in the VU Research Portal, <https://research.vu.nl/ws/portalfiles/portal/1939007/thehartwickrule.pdf>: Section 2 (the setting, pp. 131–132), Definition 1 with the competitiveness conditions (1a) and (1b) and Lemma 1 (p. 132), and Section 3, Definitions 3 and 4 (pp. 133–134). The paper also lists smoothness of $F$ among its assumptions without defining it (Section 2, p. 131); the page leaves it out.
