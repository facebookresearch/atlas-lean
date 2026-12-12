# Global attractivity of the positive equilibrium of Nicholson's blowflies equation

In Nicholson's blowflies delay equation the positive equilibrium attracts all positive solutions for every delay when the fecundity-to-mortality ratio is at most e squared; beyond it the equilibrium can lose stability as the delay increases.

Let $N'(t) = -\delta N(t) + pN(t - \tau)e^{-aN(t - \tau)}$ with $\delta, p, a, \tau > 0$ and $p > \delta$, with initial history $\phi \in C([-\tau, 0], [0,\infty))$, $\phi(0) > 0$. The positive equilibrium is $N^* = a^{-1}\ln(p/\delta)$.

**Theorem (Gurney, Blythe and Nisbet, 1980; Kulenović, Ladas and Sficas, 1992; Smith, 2011).** If $1 < p/\delta \le e^2$, every solution with such initial history converges to $N^*$, for every delay $\tau > 0$:

$$
1 < \frac{p}{\delta} \le e^2 \implies \lim_{t \to \infty}N(t) = N^* = \frac{1}{a}\ln\frac{p}{\delta}.
$$

The proof compares the equation with the one-dimensional map $x \mapsto (p/\delta)xe^{-ax}$, a Ricker map with $r = \ln(p/\delta)$, which is globally stable exactly for $r \le 2$. If $p/\delta > e^2$, the equilibrium is stable for small delays, but the characteristic equation $\lambda = -\delta + \delta(1 - \ln(p/\delta))e^{-\lambda\tau}$ has roots crossing the imaginary axis at a critical delay, where a Hopf bifurcation produces sustained oscillations.

## Depends on

None.

## Proof depends on

- [Global stability of the Ricker map for 0 < r ≤ 2](../../../../../Biology/population-dynamics/logistic-growth-equation/discrete-population-models/ricker-map-global-stability-of-x-for-0-r-2.md)
- [Local Hopf bifurcation theorem](../../../../../Biology/systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The blowflies delay differential equation, positivity and boundedness of solutions.
2. Comparison with the Ricker map and global attractivity for p/delta at most e^2 and every delay.
3. Characteristic equation, critical delay and Hopf bifurcation for p/delta greater than e^2.

## Sources

- [W. S. C. Gurney, S. P. Blythe and R. M. Nisbet, *Nicholson's blowflies revisited*, Nature 287 (1980), 17-21](https://doi.org/10.1038/287017a0)
- [M. R. S. Kulenovic, G. Ladas and Y. G. Sficas, *Global attractivity in Nicholson's blowflies*, Applicable Anal. 43 (1992), 109-124](https://doi.org/10.1080/00036819208840055)
- [H. L. Smith, An Introduction to Delay Differential Equations with Applications to the Life Sciences, Springer, 2011](https://doi.org/10.1007/978-1-4419-7646-8)
