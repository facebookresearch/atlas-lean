# Huygens’ principle for the free wave

Fix $t>0$. Let $K_t$ denote the convolution kernel of the sine propagator: it takes initial velocity to displacement at time $t$ when the initial displacement is zero. In odd space dimension $n\ge3$, $K_t$ is supported on the sphere $\{y\in\mathbb R^n:|y|=t\}$: it gives zero against every smooth test function supported away from that sphere.

In two space dimensions the kernel of the same initial-velocity problem has support the entire closed disk $\{y:|y|\le t\}$, not just its boundary.

## Depends on

- [Sine and cosine propagators for the free wave equation](sine-and-cosine-wave-propagators.md)
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Compactly supported distributions and finite order](../../../../distributions/oscillatory-integrals-and-kernels/compactly-supported-distributions.md)
- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [The Euclidean plane](../../../../potential-theory/harmonic-extension-to-a-half-space/r2.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Poisson’s formula for the two-dimensional wave equation](poisson-formula-by-descent.md)
- [Spherical mean formulas for wave propagators in odd dimensions](wave-propagators-in-odd-dimensions.md)

## Expansion

- Prove that for $f\in C_c^\infty(\mathbb R^n)$, $n\ge 2$ and $t>0$, $(-\Delta)^{-1/2} e^{-t\sqrt{-\Delta}} f(x) = \frac{c_n}{n-1} \int_{\mathbb R^n} (t^2 + |y|^2)^{-(n-1)/2} f(x - y)\, dy$ with $c_n = \Gamma(\tfrac{n+1}{2}) \pi^{-(n+1)/2}$ (Driver, 2003, §47.6.2, p. 988).
- For the same data, using the principal branch, prove that $(-\Delta)^{-1/2} \sin(t\sqrt{-\Delta}) f(x)$ is a constant multiple of $\lim_{\varepsilon \downarrow 0} \int_{\mathbb R^n} \operatorname{Im}\!\left[\bigl(|y|^2 - (t - i\varepsilon)^2\bigr)^{-(n-1)/2}\right] f(x - y)\, dy$ (used without proof in Driver, 2003, §47.6.2, p. 988).
- Prove that for the same branch, odd $n\ge 3$, $t>0$ and $|y| \ne |t|$, $\lim_{\varepsilon \downarrow 0} \operatorname{Im}\!\left[\bigl(|y|^2 - (t - i\varepsilon)^2\bigr)^{-(n-1)/2}\right] = 0$ (Driver, 2003, §47.6.2, pp. 988–989).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=210), UCSD lecture notes, June 9, 2003, §47.6.2, distributional limit for the sine kernel and its support for odd dimensions, pp. 988–989.
- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=729), UCSD lecture notes, June 9, 2003, §33.4, Figures 33.1–33.2, discussion of sharp propagation and Proposition 33.5, pp. 715–717.

## Related topics

- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md)
