# Glass-Pasternack theorem: piecewise-linear switching networks with cyclic negative feedback have a unique stable limit cycle

In piecewise-linear switching models of gene control with a cyclic negative feedback loop of at least three genes, there is a unique periodic orbit, and it attracts all solutions starting in the orthants that the loop's switching cycle visits.

Let $n\ge3$, thresholds $\theta_i>0$ and maximal production levels $\Lambda_i>\theta_i$, and let $\tilde x_i=1$ if $x_i>\theta_i$ and $0$ if $x_i<\theta_i$. Consider the cyclic loop $x_1'=-x_1+\Lambda_1(1-\tilde x_n)$ and $x_i'=-x_i+\Lambda_i\tilde x_{i-1}$ for $2\le i\le n$, with one inhibition and $n-1$ activations, on the open orthants of the thresholds. Within each orthant the solution moves straight towards its focal point; solutions are continued across threshold walls by continuity. Let $\mathcal C$ be the union of the $2n$ open orthants visited by the Boolean switching cycle of the loop, together with the walls between consecutive ones, and $\theta=(\theta_1,\dots,\theta_n)$.

**Theorem (Glass and Pasternack, 1978).** Under the hypotheses above, the system has a unique periodic orbit $\Gamma$ in $\mathcal C$, it is asymptotically stable, and every solution starting in $\mathcal C$ converges to it:

$$
x(0)\in\mathcal C\ \implies\ \operatorname{dist}\bigl(x(t),\Gamma\bigr)\to0\quad(t\to\infty).
$$

For $n=2$ the analogous loop spirals into the threshold point, and in dimension one a negative self-loop has no periodic orbit, which is why $n\ge3$ is required. In $\mathcal C$ the flow crosses each wall transversally, the return map to a wall is linear-fractional, and its contraction gives uniqueness and stability.

## Depends on

None.

## Proof depends on

- [Cycle maps, periodic orbits and chaos in Boolean Glass networks](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/multivalued-logical-networks/glass-networks/cycle-maps-periodic-orbits-and-chaos-in-boolean-glass-networks.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Glass networks with step-function regulation, focal points and the Boolean switching cycle of a negative loop.
2. Explicit flows within orthants, transversal wall crossings and the Poincare map on a threshold wall.
3. Linear-fractional form of the return map and its contraction via a Perron-Frobenius argument.
4. Existence, uniqueness and attraction of the limit cycle for n at least 3.

## Sources

- [L. Glass and J. S. Pasternack, *Stable oscillations in mathematical models of biological control systems*, Journal of Mathematical Biology 6(3) (1978), 207-223.](https://doi.org/10.1007/BF02547797)
