# Eigenfunction series for two-boundary Wiener DDM first-passage time densities

Inverting the two-boundary Wiener first-passage Laplace transform yields a rapidly convergent Fourier sine eigenfunction series for the defective first-passage time densities at both absorbing boundaries.

**Theorem.** For the two-boundary Wiener diffusion decision process $X_t = z + v t + s W_t$ with $a > 0$, $z \in (0, a)$, $s > 0$, and $v \in \mathbb{R}$, the defective first-passage time density at the lower boundary $X_T = 0$ is smooth on $(0, \infty)$ and admits the uniformly convergent (on $[\delta, \infty)$ for every $\delta > 0$) Fourier sine series

$$
f_{\mathrm{lo}}(t; v, a, z, s) = \frac{\pi s^2}{a^2} \exp\!\left(-\frac{vz}{s^2} - \frac{v^2 t}{2s^2}\right) \sum_{k=1}^{\infty} k\,\sin\!\left(\frac{\pi k z}{a}\right) \exp\!\left(-\frac{\pi^2 k^2 s^2 t}{2 a^2}\right) \qquad (t > 0).
$$

By spatial reflection $X_t \mapsto a - X_t$, the upper-boundary defective density is $f_{\mathrm{up}}(t; v, a, z, s) = f_{\mathrm{lo}}(t; -v, a, a-z, s)$.

**Derivation.** Applying Girsanov's change of measure factors out the drift exponential $\exp(-vz/s^2 - v^2 t / (2s^2))$, reducing the problem to driftless Brownian motion $s W_t$ on $(0, a)$, whose Dirichlet transition density has Fourier sine expansion

$$
p_0(t; z, x) = \frac{2}{a}\sum_{k=1}^\infty \sin\!\left(\frac{\pi k z}{a}\right)\sin\!\left(\frac{\pi k x}{a}\right)\exp\!\left(-\frac{\pi^2 k^2 s^2 t}{2a^2}\right),
$$

and the outward probability flux at $x = 0$, $\frac{s^2}{2}\partial_x p_0(t; z, 0)$, differentiates term-by-term to yield $f_{\mathrm{lo}}$. Equivalently, computing residues of $\sinh(\gamma(\theta)(a - z))/\sinh(\gamma(\theta)a)$ at the simple poles $\gamma(\theta)a = i\pi k$ ($k \ge 1$) recovers the exact same series.

## Depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)

## Proof depends on

- [Wald exponential martingale and Laplace transforms of Wiener DDM first-passage times](ddm-wald-martingale-and-laplace-transform.md)

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley, 1968, Ch. XIV, §6.
- D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage times in Wiener diffusion models," *Journal of Mathematical Psychology* 53(4) (2009), 222–230, Eqs. (3)–(6). <https://doi.org/10.1016/j.jmp.2009.02.003>
