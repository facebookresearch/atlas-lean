# Bertoin–Le Gall stochastic flows of bridges and $\Lambda$-coalescent duality

This node covers J. Bertoin and J.-F. Le Gall's stochastic flows of bridges theorem (2003, 2005) giving a pathwise flow-level duality between generalized $\Lambda$-Fleming–Viot population processes forward in time and $\Lambda$-coalescents backward in time. A *bridge* is a right-continuous nondecreasing random map $B : [0, 1] \to [0, 1]$ with exchangeable increments and $B(0) = 0, B(1) = 1$. Given any finite measure $\Lambda$ on $[0, 1]$, Bertoin and Le Gall constructed a two-parameter stochastic flow of bridges $(F_{s,t})_{-\infty < s \le t < \infty}$ satisfying the cocycle property $F_{r,s} \circ F_{s,t} = F_{r,t}$ and stationary independent increments such that:

1. Forward in time, for any initial probability measure $\mu$ on $[0, 1]$, the pushforward measure-valued process $t \mapsto F_{0,t}^{-1}(\mu)$ (via right-continuous generalized inverses) is a $\Lambda$-Fleming–Viot process.
2. Backward in time, the equivalence relation $i \sim_t j \iff F_{-t, 0}(U_i) = F_{-t, 0}(U_j)$ induced by i.i.d. uniform variables $(U_i)_{i \ge 1}$ on $[0, 1]$ is a $\Lambda$-coalescent.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of exchangeable bridges on $[0, 1]$, generalized right-continuous inverses, and bridge composition.
2. Construction of the Poisson point process of elementary bridges $B_x(u) = (1-x)u + x 1_{u \ge V}$ driven by $x^{-2}\Lambda(dx)$ (plus Brownian/Kingman component at $x = 0$) and proof of the cocycle flow $(F_{s,t})$.
3. Proof of the forward-backward duality linking $(F_{s,t})$ simultaneously to the $\Lambda$-Fleming–Viot process and the $\Lambda$-coalescent.

## Sources

- J. Bertoin and J.-F. Le Gall, "Stochastic flows associated to coalescent processes", *Probability Theory and Related Fields* 126 (2003), 261–288.
- J. Bertoin and J.-F. Le Gall, "Stochastic flows associated to coalescent processes II: Stochastic differential equations", *Annales de l'Institut Henri Poincaré (B)* 41 (2005), 307–333.
