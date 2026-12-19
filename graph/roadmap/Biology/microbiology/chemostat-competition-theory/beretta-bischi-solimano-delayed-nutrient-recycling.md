# Beretta-Bischi-Solimano stability of chemostat equations with delayed nutrient recycling

In a chemostat model with nutrient recycled from dead biomass after a distributed delay, explicit inequalities on the coefficients make the positive equilibrium stable for every delay kernel.

Let $S'(t) = D(S^0 - S(t)) - a\,\frac{S(t)}{K + S(t)}x(t) + \gamma\int_0^\infty F(s)x(t - s)\,ds$, $x'(t) = x(t)\Bigl(-D_1 + b\,\frac{S(t)}{K + S(t)}\Bigr)$, with $D, S^0, a, b, K, D_1 > 0$, $b > D_1$, recycling coefficient $0 \le \gamma < aD_1/b$, and a kernel $F \ge 0$ with $\int_0^\infty F = 1$ and finite mean; histories are continuous, nonnegative and bounded with $x > 0$. The positive equilibrium is $S^* = KD_1/(b - D_1)$, $x^* = D(S^0 - S^*)/(aD_1/b - \gamma)$, assumed to satisfy $S^* < S^0$. Set $\alpha = bKx^*/(K + S^*)^2$, $P = D + (a/b)\alpha$ and $Q = \alpha aD_1/b$.

**Theorem (Beretta, Bischi and Solimano, 1990).** The characteristic equation at $(S^*, x^*)$ is $\lambda^2 + P\lambda + Q = \alpha\gamma\hat F(\lambda)$, with $\hat F$ the Laplace transform of $F$. If

$$
P^2 \ge 2Q \ \ \text{or} \ \ \frac{P^2(4Q - P^2)}{4} > \alpha^2\gamma^2,
$$

then $|(Q - \omega^2) + iP\omega| > \alpha\gamma \ge \alpha\gamma|\hat F(i\omega)|$ for all real $\omega$ (using $Q > \alpha\gamma$), so no characteristic root crosses the imaginary axis as $\gamma$ increases from $0$, and the positive equilibrium is locally asymptotically stable for every kernel $F$. These are sufficient conditions only; the source also gives Lyapunov-functional conditions for global attraction of solutions with $x > 0$.

## Depends on

None.

## Proof depends on

- [Rouché's theorem](../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche.md)
- [Local Hopf bifurcation theorem](../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nutrient-recycling chemostat models with distributed delay kernels and their positive equilibrium.
2. The characteristic equation and kernel-independent bounds using the modulus of the Laplace transform on the imaginary axis.
3. Absolute (kernel-independent) local stability under the explicit inequalities.

## Sources

- [E. Beretta, G. I. Bischi and F. Solimano, *Stability in chemostat equations with delayed nutrient recycling*, J. Math. Biol. 28 (1990), 99-111](https://doi.org/10.1007/BF00171521)
