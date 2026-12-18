# Young's theory of stochastically stable conventions via resistance trees

For adaptive play with small mistake rates, the stochastically stable states are exactly those of minimal stochastic potential, computed from minimal-resistance rooted trees; in weakly acyclic games they are conventions.

Let $P^\varepsilon$, $\varepsilon \in (0, \bar\varepsilon]$, be Markov chains on a finite state space $Z$ forming a regular perturbed Markov process: each $P^\varepsilon$ is irreducible and aperiodic, $P^\varepsilon \to P^0$ as $\varepsilon \to 0$, and for every pair with $P^\varepsilon_{zz'} > 0$ for some $\varepsilon$ there is $r(z, z') \ge 0$ with $\lim_{\varepsilon\to0}\varepsilon^{-r(z,z')}P^\varepsilon_{zz'} \in (0, \infty)$ ($r(z, z') = 0$ iff $P^0_{zz'} > 0$); pairs with $P^\varepsilon_{zz'} = 0$ for all $\varepsilon$ are forbidden. The resistance of a path is the sum of its transition resistances; for recurrence classes $E_j$ of $P^0$, the stochastic potential $\gamma_j$ is the minimum total resistance of a spanning tree on the classes rooted at $E_j$, edges weighted by least path resistances.

**Theorem (Young, 1993).** The stationary distributions $\mu^\varepsilon$ converge as $\varepsilon \to 0$ to a stationary distribution $\mu^0$ of $P^0$, and

$$
\mu^0(z) > 0 \iff z \in E_j \ \text{with } \gamma_j = \min_k\gamma_k.
$$

Adaptive play with memory $m$, sample size $s$ and mistake rate $\varepsilon$ is regular. A game is weakly acyclic if from every pure profile a best-reply path (each step one player switches to a best reply) leads to a strict Nash equilibrium; let $L_G$ be the maximum over profiles of the length of the shortest such path. If $G$ is weakly acyclic and $s \le m/(L_G + 2)$, the recurrence classes of unperturbed adaptive play are conventions (repeated strict Nash equilibria), so the stochastically stable states are conventions; in $2 \times 2$ coordination games, for $s$ large, they are the risk-dominant conventions.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Regular perturbed Markov processes and adaptive play with bounded memory and sampling.
2. Resistance, rooted trees and the stochastic-potential characterization via the Markov chain tree theorem.
3. Weak acyclicity, convergence of unperturbed adaptive play to conventions, and risk-dominance selection.

## Sources

- [H. P. Young, *The evolution of conventions*, Econometrica 61 (1993), 57-84](https://doi.org/10.2307/2951778)
