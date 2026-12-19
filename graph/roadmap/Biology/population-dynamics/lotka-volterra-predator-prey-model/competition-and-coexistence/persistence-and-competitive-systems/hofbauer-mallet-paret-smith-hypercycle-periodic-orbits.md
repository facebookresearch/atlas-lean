# Hofbauer-Mallet-Paret-Smith stable periodic solutions of the hypercycle

The elementary hypercycle with at least five members has an orbitally asymptotically stable periodic orbit in the interior of the simplex, where its interior equilibrium is unstable.

Let $n \ge 5$, $k_1, \dots, k_n > 0$, and consider $x_i' = x_i\bigl(k_ix_{i-1} - \sum_{j=1}^n k_jx_jx_{j-1}\bigr)$ with $x_0 = x_n$ on the simplex $S_n = \{x \in \mathbb{R}^n_+ : \sum_i x_i = 1\}$. The system is permanent and has a unique interior equilibrium, which is unstable for $n \ge 5$.

**Theorem (Hofbauer, Mallet-Paret and Smith, 1991).** For every $n \ge 5$ and all positive rates $k_i$, the hypercycle has a nonconstant periodic orbit $\gamma$ in the interior of $S_n$ that is orbitally asymptotically stable:

$$
\exists\, \gamma \subset \operatorname{int} S_n \ \text{periodic}, \quad \operatorname{dist}\bigl(x(t), \gamma\bigr) \to 0 \ \text{for } x(0) \ \text{near } \gamma.
$$

For $n \le 4$ the interior equilibrium is asymptotically stable (globally for $n \le 3$).

## Depends on

None.

## Proof depends on

- [Schuster-Sigmund-Wolff permanence of the hypercycle](schuster-sigmund-wolff-hypercycle-permanence.md)
- [Poincaré–Bendixson theorem](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Eigen–Schuster hypercycle equations and their permanence.
2. Linearization at the interior equilibrium and its instability for n at least 5.
3. Existence of a stable periodic orbit using the cyclic monotone feedback structure and a Poincaré–Bendixson theory for cyclic systems.

## Sources

- [J. Hofbauer, J. Mallet-Paret and H. L. Smith, *Stable periodic solutions for the hypercycle system*, J. Dynam. Differential Equations 3 (1991), 423-436](https://doi.org/10.1007/BF01049740)
