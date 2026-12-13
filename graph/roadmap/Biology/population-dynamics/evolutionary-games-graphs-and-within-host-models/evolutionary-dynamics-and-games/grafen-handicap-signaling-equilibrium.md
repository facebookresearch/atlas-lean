# Grafen's biological handicap signaling equilibrium theorem

This node covers A. Grafen's game-theoretic formalization (1990) of Zahavi's handicap principle for honest biological signaling. A signaler has private quality $q \in [q_{\min}, q_{\max}]$ and chooses a signal level $a = A(q) \ge 0$; a receiver observes $a$ and chooses a response $p = P(a)$ estimating quality. Signaler fitness $w(a, p, q)$ increases with receiver response ($w_2 > 0$), decreases with signaling cost ($w_1 < 0$), and satisfies the Spence–Mirrlees single-crossing condition that higher-quality signalers pay strictly lower marginal cost per unit signal relative to benefit:

$$
\frac{\partial}{\partial q}\left(\frac{w_1(a, p, q)}{w_2(a, p, q)}\right) > 0.
$$

Grafen proved that under this single-crossing condition, there exists an evolutionarily stable *separating* (honest) signaling equilibrium $(A^*, P^*)$ in which $A^*(q)$ is strictly increasing, $P^*(A^*(q)) = q$, and signals are strictly costly at equilibrium (a true handicap); conversely, at any differentiable honest ESS, signals must be costly and satisfy the incentive-compatibility differential equation.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal definition of the continuous-type asymmetric signaling game $(A, P)$, fitness $w(a, p, q)$, receiver optimality $P(a) = \mathbb{E}[q \mid A(q) = a]$, and separating ESS.
2. Necessary differential condition (local incentive compatibility) and necessity of positive marginal cost ($w_1 < 0$) at any smooth honest signaling equilibrium.
3. Existence proof of the separating ESS via integration of the incentive-compatibility ODE under the single-crossing condition and boundary condition $A^*(q_{\min}) = 0$.

## Sources

- A. Grafen, "Biological signals as handicaps", *Journal of Theoretical Biology* 144 (1990), 517–546.
- A. Zahavi, "Mate selection—a selection for a handicap", *Journal of Theoretical Biology* 53 (1975), 205–214.
