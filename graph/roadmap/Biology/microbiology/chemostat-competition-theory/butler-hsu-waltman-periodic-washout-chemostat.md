# Butler-Hsu-Waltman coexistence in the chemostat with periodic washout rate

Two species competing for one nutrient in a chemostat with periodically varying dilution rate can coexist on a positive periodic orbit when each species can invade the other's periodic state.

Let $S' = (S^0 - S)D(t) - x_1p_1(S) - x_2p_2(S)$, $x_i' = x_i(p_i(S) - D(t))$, $i = 1, 2$, with $S^0 > 0$, $D$ continuous, positive and $\omega$-periodic, and $p_i \in C^1$ increasing with $p_i(0) = 0$ (yields normalized to $1$). The total $S + x_1 + x_2$ tends to $S^0$, reducing the system to $x_i' = x_i\bigl(p_i(S^0 - x_1 - x_2) - D(t)\bigr)$ on $\{x_1 + x_2 \le S^0\}$. Assume each species alone survives, $\omega^{-1}\int_0^\omega (p_i(S^0) - D(t))\,dt > 0$, so there is a unique positive $\omega$-periodic solution $\tilde x_i$ of species $i$ alone.

**Theorem (Butler, Hsu and Waltman, 1985).** If each semitrivial periodic solution can be invaded by the other species, that is, for $\{i, j\} = \{1, 2\}$

$$
\frac{1}{\omega}\int_0^\omega\Bigl(p_j\bigl(S^0 - \tilde x_i(t)\bigr) - D(t)\Bigr)\,dt > 0,
$$

then there is a positive $\omega$-periodic solution with both species present and the system is uniformly persistent; if one semitrivial periodic solution is not invadable and the other is, the non-invadable one attracts all solutions with both species initially present (generically). Periodic forcing thus permits coexistence that is impossible in the autonomous chemostat.

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Global dynamics of the single-species chemostat](../../../Biology/population-dynamics/chemostat/global-dynamics-of-the-single-species-chemostat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Chemostat with periodic dilution rate and reduction by conservation of total nutrient.
2. Semitrivial periodic solutions and invasion criteria through time-averaged growth rates (Floquet exponents).
3. Planar competitive period map, existence of a positive periodic solution and uniform persistence.

## Sources

- [G. J. Butler, S. B. Hsu and P. Waltman, *A mathematical model of the chemostat with periodic washout rate*, SIAM J. Appl. Math. 45 (1985), 435-449](https://doi.org/10.1137/0145025)
