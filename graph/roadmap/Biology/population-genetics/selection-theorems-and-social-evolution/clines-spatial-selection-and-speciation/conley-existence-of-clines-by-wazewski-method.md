# Conley's existence theorem for clines

Conley used Wazewski's topological retract method to prove that the stationary migration–selection equation on the line, with selection favouring opposite alleles on the two half-lines and arbitrary dominance, has a monotone cline joining the two monomorphic states.

Let $f \in C^1([0,1])$ satisfy $f(0) = f(1) = 0$ and $f > 0$ on $(0,1)$, let $g : \mathbb{R} \to \mathbb{R}$ be bounded and piecewise continuous with $g < 0$ on $(-\infty, 0)$, $g > 0$ on $(0, \infty)$ and $\int_{-\infty}^0|g| = \int_0^\infty g = \infty$, and consider $u'' + g(x)f(u) = 0$ on $\mathbb{R}$.

**Theorem (Conley, 1975).** Under the hypotheses above, there exists a solution $u \in C^1(\mathbb{R})$, satisfying the equation wherever $g$ is continuous, such that

$$
0 < u(x) < 1, \quad u'(x) > 0 \ \ (x \in \mathbb{R}), \qquad \lim_{x \to -\infty}u(x) = 0, \quad \lim_{x \to \infty}u(x) = 1,
$$

obtained by showing with Wazewski's method that some trajectory of the nonautonomous phase-plane system never leaves the region $\{0 < u < 1, u' > 0\}$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary cline equation and its nonautonomous phase-plane system.
2. Wazewski's retract principle and the exit set of $\{0 < u < 1, u' > 0\}$.
3. Limits of the non-exiting trajectory and monotonicity.

## Sources

- [C. Conley, *An application of Wazewski's method to a non-linear boundary value problem which arises in population genetics*, J. Math. Biol. 2 (1975), 241–249](https://doi.org/10.1007/bf00277153)
