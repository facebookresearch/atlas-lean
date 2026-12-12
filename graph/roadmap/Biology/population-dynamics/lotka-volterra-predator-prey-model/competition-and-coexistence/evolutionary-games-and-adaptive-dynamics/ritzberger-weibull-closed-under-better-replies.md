# Ritzberger-Weibull asymptotic stability of sets closed under better replies

Under any regular sign-preserving selection dynamics, a face of mixed-strategy profiles is asymptotically stable exactly when its pure-strategy set is closed under weakly better replies; pure stable states are strict Nash equilibria.

Let $G$ be a finite $n$-player normal-form game with pure strategy sets $S_1, \dots, S_n$ and mixed-strategy polyhedron $\Theta = \prod_i \Delta(S_i)$. A regular selection dynamics $\dot x_{ih} = g_{ih}(x)x_{ih}$ on $\Theta$ (Lipschitz growth rates with $\sum_h g_{ih}(x)x_{ih} = 0$) is sign preserving if $\operatorname{sign} g_{ih}(x) = \operatorname{sign}\bigl(u_i(e_h, x_{-i}) - u_i(x)\bigr)$ whenever $x_{ih} > 0$. For a product set $H = \prod_i H_i$, $H_i \subseteq S_i$ nonempty, let $\Theta(H)$ be the face of profiles supported in $H$.

**Theorem (Ritzberger and Weibull, 1995).** For every regular sign-preserving selection dynamics, $\Theta(H)$ is asymptotically stable if and only if $H$ is closed under weakly better replies, i.e. every pure strategy that does at least as well as the current profile against some $x \in \Theta(H)$ already lies in $H$:

$$
\Theta(H) \ \text{asymptotically stable} \iff \bigl(u_i(e_h, x_{-i}) \ge u_i(x),\ x \in \Theta(H)\bigr) \Rightarrow h \in H_i.
$$

In particular a pure profile is asymptotically stable if and only if it is a strict Nash equilibrium, and every asymptotically stable face contains an essential component of Nash equilibria.

## Depends on

None.

## Proof depends on

- [Nash's theorem](../../../../../GameTheory/noncooperative-games/price-of-anarchy/mixed-nash-equilibria-nonempty.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Regular sign-preserving selection dynamics for multipopulation normal-form games, including the replicator dynamics.
2. Sets closed under weakly better replies and the corresponding faces of the strategy polyhedron.
3. Proof of the equivalence and consequences for strict equilibria and strategic stability.

## Sources

- [K. Ritzberger and J. W. Weibull, *Evolutionary selection in normal-form games*, Econometrica 63 (1995), 1371-1399](https://doi.org/10.2307/2171774)
