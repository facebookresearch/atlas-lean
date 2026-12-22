# Necessary conditions and time-average convergence for permanence

Any permanent $n$-species Lotka–Volterra system possesses a unique strictly positive equilibrium $x^* = -A^{-1} r \in \mathbb{R}_{>0}^n$, satisfies the index sign condition $(-1)^n \det(A) > 0$, and has the property that time averages of every positive trajectory converge to $x^*$.

**Setting.** Let $\dot{x}_i = x_i(r_i + (A x)_i)$ be a generalized $n$-species Lotka–Volterra system on $\mathbb{R}_{\ge 0}^n$ ($n \ge 1$, $r \in \mathbb{R}^n$, $A \in \mathbb{R}^{n \times n}$).

**Theorem (Hofbauer–Sigmund necessary permanence conditions).** Suppose the GLV system is permanent. Then:

1. **Existence and uniqueness of the interior equilibrium:** The linear equation $r + A x^* = 0$ has a unique solution $x^* \in \mathbb{R}_{>0}^n$.
2. **Determinant sign condition:** The interaction matrix is nonsingular and satisfies

$$(-1)^n \det(A) > 0.$$

3. **Time-average convergence:** Along every solution $x(t)$ starting in $\mathbb{R}_{>0}^n$, the Cesàro time averages converge to the unique interior equilibrium:

$$\lim_{T \to \infty} \frac{1}{T} \int_0^T x(t)\, dt = x^*.$$

In particular, permanence is impossible if $\det(A) = 0$, if $(-1)^n \det(A) < 0$, or if $r + A x = 0$ has no strictly positive solution.

## Depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Time averages of interior orbits converge to the interior equilibrium](../../../../replicator-dynamics-and-evolutionary-stability/replicator-dynamics/time-averages-of-interior-lotka-volterra-replicator-orbits-converge-to.md)

## Proof depends on

- [Generalized n-species Lotka–Volterra system and permanence](generalized-n-species-lotka-volterra-system.md)
- [Time averages of interior orbits converge to the interior equilibrium](../../../../replicator-dynamics-and-evolutionary-stability/replicator-dynamics/time-averages-of-interior-lotka-volterra-replicator-orbits-converge-to.md)

## Sources

- J. Hofbauer and K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge University Press (1998), Ch. 5 (§5.2, time averages of interior orbits) and Ch. 13 (Theorem 13.4.1 and Theorem 13.5.1). <https://doi.org/10.1017/cbo9781139173179>
