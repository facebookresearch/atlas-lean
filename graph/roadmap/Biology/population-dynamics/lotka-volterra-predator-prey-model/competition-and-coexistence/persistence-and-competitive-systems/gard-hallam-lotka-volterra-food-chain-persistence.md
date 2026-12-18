# Gard-Hallam persistence criterion for Lotka-Volterra food chains

A Lotka–Volterra food chain with positive coefficients is persistent if and only if it has an interior equilibrium, equivalently if the top species can invade the stable equilibrium of the shorter chain.

For $n \ge 2$ let $x_1' = x_1(a_{10} - a_{11}x_1 - a_{12}x_2)$, $x_j' = x_j(-a_{j0} + a_{j,j-1}x_{j-1} - a_{jj}x_j - a_{j,j+1}x_{j+1})$ for $2 \le j \le n$ with $a_{n,n+1} = 0$, on $\mathbb{R}^n_+$, where all $a_{ij} > 0$. Persistence means $\liminf_{t \to \infty} x_j(t) > 0$ for all $j$ along every interior solution.

**Theorem (Gard and Hallam, 1979).** The food chain is persistent if and only if it has an equilibrium $x^* \in (0, \infty)^n$; in that case $x^*$ is globally asymptotically stable in the open orthant, and otherwise the top species $x_n$ tends to $0$. Equivalently, with $\hat x$ the globally stable saturated equilibrium of the chain of length $n - 1$ (extended by $x_n = 0$),

$$
\text{persistence} \iff -a_{n0} + a_{n,n-1}\hat x_{n-1} > 0.
$$

## Depends on

None.

## Proof depends on

- [Diagonal stability and global stability of Lotka–Volterra equilibria](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/goh-volterra-lyapunov-diagonal-stability-implies-global-stability-of-t.md)
- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lotka–Volterra food chains and their nested boundary equilibria.
2. The Volterra Lyapunov function with diagonal weights making the interaction matrix dissipative.
3. Equivalence of persistence, existence of an interior equilibrium and positive invasion rate of the top species.

## Sources

- [T. C. Gard and T. G. Hallam, *Persistence in food webs - I. Lotka-Volterra food chains*, Bull. Math. Biol. 41 (1979), 877-891](https://doi.org/10.1016/s0092-8240%2879%2980024-5)
