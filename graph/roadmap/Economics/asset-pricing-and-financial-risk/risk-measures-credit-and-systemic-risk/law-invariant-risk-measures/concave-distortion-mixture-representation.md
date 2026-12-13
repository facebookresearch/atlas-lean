# Mixture representation of concave distortion functions

A **concave distortion function** is a concave, nondecreasing function $\psi\colon[0,1]\to[0,1]$ with $\psi(0)=0$ and $\psi(1)=1$.

**Theorem.** Every concave distortion function $\psi$ admits a unique Borel probability measure $\mu$ on $[0,1]$ such that

$$
\psi(s) = \mu(\{0\})\,\mathbf{1}_{(0,1]}(s) + \int_{(0,1]} \min\!\left(\frac{s}{\lambda}, 1\right)\,\mu(d\lambda), \qquad s \in [0,1].
$$

## Proof route

Set $\mu(\{0\}) = \lim_{s\downarrow 0}\psi(s)$. On $(0,1]$, $\psi$ is concave, continuous and nondecreasing, so its right derivative $\psi'_+$ is nonnegative, right-continuous and nonincreasing. Defining $\mu((0,\lambda])$ so that $\psi'_+(s) = \int_{(s,1]} \lambda^{-1}\,\mu(d\lambda)$ (using the Lebesgue–Stieltjes measure of $-\psi'_+$ weighted by $\lambda$, with atom $\psi'_+(1-)$ at $1$) yields a Borel probability measure $\mu$ on $[0,1]$ whose Fubini integral recovers $\psi(s) - \psi(0+) = \int_0^s \psi'_+(t)\,dt = \int_{(0,1]} \min(s/\lambda, 1)\,\mu(d\lambda)$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Chapter 4 (integral representation of concave distortion functions).
