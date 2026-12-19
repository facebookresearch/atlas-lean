# Enciso-Smith-Sontag theorem: systems decomposable into monotone subsystems with negative feedback converge when a discrete map has a globally attracting fixed point

A system that is not monotone but can be written as a monotone input-output system closed under negative feedback has a globally attracting equilibrium whenever an associated discrete map has a globally attracting fixed point.

Let $x'=f(x)$ on a closed set $X\subseteq\mathbb R^n$ be decomposable as $x'=g(x,h(x))$, where $x'=g(x,u)$ is a monotone control system with respect to orthant orders on states and inputs, $h$ is monotone, and the closed loop has negative feedback ($g$ increasing in $u$ and $h$ decreasing, or vice versa). Assume the open-loop system has a static input-to-state characteristic $k_x$ (for each constant input a globally attracting equilibrium) and set $k=h\circ k_x$. Embed the system into $x'=g(x,h(z))$, $z'=g(z,h(x))$, which is monotone.

**Theorem (Enciso, Smith and Sontag, 2006).** Under the hypotheses above, if all solutions are bounded and the discrete iteration $u_{j+1}=k(u_j)$ has a unique globally attracting fixed point $\bar u$, then the original system has a globally attracting equilibrium $k_x(\bar u)$:

$$
u_{j+1}=k(u_j)\to\bar u\ \ \forall u_0\quad\implies\quad x(t)\to k_x(\bar u)\ \ \forall x(0)\in X .
$$

This extends the Angeli-Sontag small-gain theorem for negative feedback loops of monotone systems to systems whose interaction graphs are not sign-consistent, by duplicating variables to restore monotonicity.

## Depends on

None.

## Proof depends on

- [Characteristic-based feedback theorems for monotone input-output systems](../../../../Biology/systems-biology/reaction-network-structure/monotone-systems-and-sign-consistency/characteristic-based-feedback-theorems-for-monotone-io-systems.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Monotone control systems and input-to-state characteristics.
2. Decomposition of a nonmonotone system into a monotone system with negative feedback; the symmetric embedding.
3. Convergence of the embedded monotone system via the discrete characteristic map.
4. Global attractivity of the equilibrium of the original system.

## Sources

- [G. A. Enciso, H. L. Smith and E. D. Sontag, *Nonmonotone systems decomposable into monotone systems with negative feedback*, Journal of Differential Equations 224(1) (2006), 205-227.](https://doi.org/10.1016/j.jde.2005.05.007)
