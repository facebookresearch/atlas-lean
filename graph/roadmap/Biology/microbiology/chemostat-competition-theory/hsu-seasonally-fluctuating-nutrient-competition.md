# Hsu's competition model for a seasonally fluctuating nutrient

In a chemostat with seasonally varying nutrient input, a species whose uptake is uniformly superior excludes its competitors, and a species persists alone exactly when its averaged growth on the supply exceeds the dilution rate.

Let $S' = D(S^0(t) - S) - \sum_{i=1}^n x_ip_i(S)$, $x_i' = x_i(p_i(S) - D)$ with $D > 0$, $S^0$ continuous, positive and $\omega$-periodic, and $p_i \in C^1$ increasing with $p_i(0) = 0$. Let $\Sigma^*$ be the periodic solution of $\Sigma' = D(S^0(t) - \Sigma)$.

**Theorem (Hsu, 1980).** Species $i$ alone persists (converges to a positive periodic solution) if and only if $\omega^{-1}\int_0^\omega (p_i(\Sigma^*(t)) - D)\,dt > 0$, and otherwise washes out. If $p_1(S) > p_j(S)$ for all $S > 0$ and all $j \ge 2$, and species 1 persists alone, then every solution with $x_1(0) > 0$ satisfies

$$
\lim_{t \to \infty} x_j(t) = 0 \ (j \ge 2), \qquad \lim_{t \to \infty}\bigl|x_1(t) - \tilde x_1(t)\bigr| = 0,
$$

where $\tilde x_1$ is the positive periodic solution of species 1 alone. The proof compares the logarithmic growth of the ratios $x_j/x_1$.

## Depends on

None.

## Proof depends on

- [Stability of periodic linear systems from Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/stability-of-periodic-linear-systems-from-floquet-multipliers.md)
- [Gronwall inequality](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonautonomous chemostat with periodic nutrient input and its asymptotically periodic limiting system.
2. Single-species persistence via the averaged growth rate.
3. Exclusion by the uniformly superior species through monotonicity of the ratios x_j/x_1.

## Sources

- [S. B. Hsu, *A competition model for a seasonally fluctuating nutrient*, J. Math. Biol. 9 (1980), 115-132](https://doi.org/10.1007/bf00275917)
