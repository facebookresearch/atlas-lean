# Hopfield graded-response networks: energy descent and high-gain limit of the energy minima

For Hopfield's continuous network with symmetric couplings and sigmoid neurons, an energy function decreases along trajectories, and as the gain grows its minimum value converges to the minimum of the binary Hopfield energy over the corners of the hypercube, with convergence of the minimizers under uniqueness.

Let $C_i \dot u_i = \sum_j T_{ij} V_j - u_i/R_i + I_i$, $V_i = g(\lambda u_i)$, $i = 1, \dots, n$, with $C_i, R_i > 0$, $T$ symmetric with $T_{ii} = 0$, $I \in \mathbb{R}^n$, gain $\lambda > 0$, and $g : \mathbb{R} \to (-1, 1)$ a smooth increasing bijection with $g' > 0$ and $\int_{-1}^{1} |g^{-1}(s)|\, ds < \infty$ (for example $g = \tanh$). Let $E_0(V) = -\frac{1}{2} V^\top T V - I^\top V$ be the binary Hopfield energy, extended to the cube $[-1,1]^n$.

**Theorem (Hopfield, 1984).** Under the hypotheses above, the energy $E_\lambda$ defined below satisfies, along every solution,

$$
E_\lambda(V) = E_0(V) + \frac{1}{\lambda} \sum_{i} \frac{1}{R_i} \int_0^{V_i} g^{-1}(s)\, ds, \qquad \frac{d}{dt} E_\lambda\big(V(t)\big) = -\sum_i \frac{C_i\, \dot V_i^2}{\lambda\, g'\big(g^{-1}(V_i)\big)} \le 0 ,
$$

with equality only at equilibria. Moreover $E_\lambda \to E_0$ uniformly on $[-1,1]^n$ as $\lambda \to \infty$; since $T_{ii} = 0$, $E_0$ is affine in each coordinate, so its minimum over the cube is attained at a vertex, i.e. at a global minimum of the binary Hopfield energy on $\{-1, 1\}^n$. Since $g^{-1}(s) \to \pm\infty$ as $s \to \pm 1$, the minimum of $E_\lambda$ over the closed cube is attained in the open cube, and $\min_{(-1,1)^n} E_\lambda \to \min_{\{-1,1\}^n} E_0$, and every limit point of global minimizers of $E_\lambda$ is a minimizer of $E_0$ on the cube; when $E_0$ has a unique minimizer on the cube, it is a vertex and the global minimizers of $E_\lambda$ converge to it.

## Depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Cohen–Grossberg Lyapunov function for competitive networks](../../hopfield-networks/cohen-grossberg-theorem-global-lyapunov-function-and-convergence-for-s.md)

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Cohen–Grossberg Lyapunov function for competitive networks](../../hopfield-networks/cohen-grossberg-theorem-global-lyapunov-function-and-convergence-for-s.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The continuous network, its energy and the computation of dE/dt using V_i = g(lambda u_i) and the symmetry of T.
2. Uniform convergence of E_lambda to E_0 on the cube from the integrability of g^{-1}.
3. Multilinearity of E_0 (zero diagonal), attainment of its minimum at a vertex, and convergence of minimum values and minimizers.

## Sources

- [J. J. Hopfield, *Neurons with graded response have collective computational properties like those of two-state neurons*, Proc. Natl. Acad. Sci. USA 81 (1984), 3088-3092](https://doi.org/10.1073/pnas.81.10.3088)
