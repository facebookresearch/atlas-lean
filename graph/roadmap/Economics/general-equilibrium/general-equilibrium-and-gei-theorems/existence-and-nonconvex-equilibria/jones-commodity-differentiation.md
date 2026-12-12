# Jones competitive model of commodity differentiation

Jones gave a model of differentiated commodities as measures on a characteristics space in which nearby characteristics need not be close substitutes, and proved existence of competitive equilibrium with continuous prices under a properness condition.

**Setting.** As in the measure-space model, $K$ is a compact metric space, bundles are elements of $M_+(K)$ and prices are elements of $C(K)$ acting by $\langle p,\mu\rangle=\int_K p\,d\mu$. Consumers $i=1,\dots,m$ have endowments $\omega_i\in M_+(K)$ with $\omega=\sum_i\omega_i\neq 0$ and complete, transitive, convex, monotone preferences on $M_+(K)$ whose upper contour sets are weak-star closed on norm-bounded sets and whose lower contour sets are norm closed.

**Properness.** There are $v\in M_+(K)\setminus\{0\}$ and a weak-star open neighborhood $U$ of $0$ such that $\mu-\alpha v+\alpha z\succsim_i\mu$ with $\alpha>0$ implies $z\notin U$, for all $i$ and all $\mu\in M_+(K)$.

**Theorem (Jones 1984).** Under these assumptions there are an allocation $x^*$ with $\sum_i x_i^*=\omega$ and $p\in C(K)$, $p\ge 0$, $p\neq 0$, such that for every $i$

$$
\langle p,x_i^*\rangle=\langle p,\omega_i\rangle\quad\text{and}\quad\mu\succ_i x_i^*\ \Longrightarrow\ \langle p,\mu\rangle\ge\langle p,\omega_i\rangle,
$$

with strict inequality, hence a competitive equilibrium, whenever every $\langle p,\omega_i\rangle>0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Solve finite-characteristic subeconomies and normalize their prices.
- Use the weak-star properness neighborhood, uniform across agents and bundles, to show the finite price functions are uniformly bounded and equicontinuous on $K$.
- Pass to limits by Arzela-Ascoli for prices and weak-star compactness for allocations, using the stated closedness of contour sets to preserve optimality.

## Sources

- [Jones (1984), A Competitive Model of Commodity Differentiation, Econometrica 52, 507-530](https://doi.org/10.2307/1911501)
