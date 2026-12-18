# Wolkowicz-Zhao N-species competition in a periodic chemostat

In a periodic chemostat, a species persists alone exactly when its averaged growth on the periodic washout nutrient exceeds dilution, and two competitors are decided by invasion exponents of the semitrivial periodic states.

Let $S' = (S^0(t) - S)D(t) - \sum_{i=1}^Nx_ip_i(t, S)/y_i$, $x_i' = x_i(p_i(t, S) - D(t))$, where $S^0, D$ are continuous, positive and $\omega$-periodic, $y_i > 0$, and $p_i(t, S)$ is continuous, $\omega$-periodic in $t$ and increasing in $S$ with $p_i(t, 0) = 0$. The total $\Sigma = S + \sum_ix_i/y_i$ converges to the periodic washout solution $S^*$ of $\Sigma' = D(t)(S^0(t) - \Sigma)$.

**Theorem (Wolkowicz and Zhao, 1998).** (i) Species $i$ alone converges to a unique positive $\omega$-periodic solution $\tilde x_i$ if $\int_0^\omega(p_i(t, S^*(t)) - D(t))\,dt > 0$, and washes out if this integral is negative. (ii) For two species, with invasion exponents

$$
\Lambda_{j|i} = \int_0^\omega\Bigl(p_j\bigl(t, S^*(t) - \tilde x_i(t)/y_i\bigr) - D(t)\Bigr)\,dt,
$$

if $\Lambda_{2|1} > 0$ and $\Lambda_{1|2} > 0$ there is a positive $\omega$-periodic solution and the system is uniformly persistent; if $\Lambda_{1|2} > 0$ and there is no positive periodic solution, every solution with $x_1(0) > 0$ and $x_2(0) > 0$ converges to $(S^* - \tilde x_1/y_1, \tilde x_1, 0)$; symmetrically for species 2. Solutions with $x_1(0) = 0$ stay on that invariant face and are governed by (i).

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Periodic chemostat model, conservation of total nutrient and the limiting periodic system.
2. Single-species periodic states and Floquet-type invasion exponents.
3. The period map as a monotone competitive map for two species: persistence and exclusion alternatives.

## Sources

- [G. S. K. Wolkowicz and X.-Q. Zhao, *N-species competition in a periodic chemostat*, Differential Integral Equations 11 (1998), 465-491](https://doi.org/10.57262/die/1367341063)
