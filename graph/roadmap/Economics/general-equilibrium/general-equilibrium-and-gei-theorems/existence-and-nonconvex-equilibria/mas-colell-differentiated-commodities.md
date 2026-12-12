# Mas-Colell equilibrium with differentiated commodities

Mas-Colell modelled differentiated products by letting commodity bundles be measures on a compact space of characteristics and proved that such economies have competitive equilibria with prices given by continuous functions of characteristics.

**Setting.** Let $K$ be a compact metric space of characteristics and $M(K)$ the space of finite signed Borel measures on $K$, with positive cone $M_+(K)$ and the weak-star topology from the pairing with $C(K)$, $\langle p,\mu\rangle=\int_K p\,d\mu$. Consumers $i=1,\dots,m$ have consumption set $M_+(K)$, endowment $\omega_i\in M_+(K)$ with $\omega=\sum_i\omega_i\neq 0$, and complete, transitive, convex, monotone preferences ($\mu\ge\nu$ implies $\mu\succsim_i\nu$) that are weak-star continuous on norm-bounded subsets of $M_+(K)$.

**Theorem (Mas-Colell 1975).** There are an allocation $x^*$ with $\sum_i x_i^*=\omega$ and a price $p\in C(K)$, $p\ge 0$, $p\neq 0$, such that for every $i$

$$
\langle p,x_i^*\rangle=\langle p,\omega_i\rangle\quad\text{and}\quad\mu\succ_i x_i^*\ \Longrightarrow\ \langle p,\mu\rangle\ge\langle p,\omega_i\rangle .
$$

If $\langle p,\omega_i\rangle>0$ for every $i$, the inequality is strict and $(x^*,p)$ is a competitive equilibrium.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Approximate $K$ by finite subsets and solve the finite-commodity economies supported on them.
- Use weak-star continuity on bounded sets to bound marginal rates of substitution between nearby characteristics, which makes the finite-dimensional price functions equicontinuous.
- Apply Arzela-Ascoli to extract a continuous limit price and weak-star compactness of bounded sets of measures for the allocations, then verify the quasi-equilibrium conditions.

## Sources

- [Mas-Colell (1975), A model of equilibrium with differentiated commodities, Journal of Mathematical Economics 2, 263-295](https://doi.org/10.1016/0304-4068(75)90028-2)
