# Smith competitive coexistence in an oscillating chemostat

With a periodically varying input nutrient concentration, two competitors for one resource can coexist: when both semitrivial periodic states are invadable, the system is persistent and an order interval of positive periodic solutions attracts.

Let $S' = D(S^0(t) - S) - x_1p_1(S) - x_2p_2(S)$, $x_i' = x_i(p_i(S) - D)$ with $D > 0$ constant, $S^0$ continuous, positive and $\omega$-periodic, and $p_i \in C^1$ increasing with $p_i(0) = 0$. The total $\Sigma = S + x_1 + x_2$ converges to the unique periodic solution $\Sigma^*$ of $\Sigma' = D(S^0(t) - \Sigma)$, reducing the system to $x_i' = x_i(p_i(\Sigma^*(t) - x_1 - x_2) - D)$, whose period map is a planar competitive map.

**Theorem (Smith, 1981).** Suppose each species alone has a positive periodic solution $\tilde x_i$ and each can invade the other's, i.e. for $\{i, j\} = \{1, 2\}$

$$
\frac{1}{\omega}\int_0^\omega\Bigl(p_j\bigl(\Sigma^*(t) - \tilde x_i(t)\bigr) - D\Bigr)\,dt > 0.
$$

Then there exists a positive $\omega$-periodic solution, the system is uniformly persistent, and the order interval between a minimal and a maximal positive periodic solution attracts every solution with both species initially present; when there is a unique positive periodic solution it is globally attracting for such solutions. Hence a fluctuating nutrient supply permits coexistence of two competitors on a single resource.

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Global dynamics of the single-species chemostat](../../../Biology/population-dynamics/chemostat/global-dynamics-of-the-single-species-chemostat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The chemostat with periodic nutrient input and reduction by conservation.
2. Semitrivial periodic states and invasion exponents.
3. Competitive structure of the period map, existence of positive periodic orbits and the attracting order interval.

## Sources

- [H. L. Smith, *Competitive coexistence in an oscillating chemostat*, SIAM J. Appl. Math. 40 (1981), 498-522](https://doi.org/10.1137/0140042)
