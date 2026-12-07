# Failure of exponential mixing on the flat two-torus

For the geodesic flow on the flat $2$-torus $S\mathbb{T}^2 = \mathbb{T}^2 \times S^1$, correlations of smooth zero-mean observables do not decay exponentially: angle-dependent observables have constant nonzero autocorrelation, and base Fourier modes $e^{i k \cdot x}$ ($k \in \mathbb{Z}^2 \setminus \{0\}$) have autocorrelation $J_0(|k| t) = O(t^{-1/2})$.

Let $\varphi_t(x, \theta) = (x + t v(\theta), \theta)$ ($v(\theta) = (\cos\theta, \sin\theta)$) be the unit geodesic flow on $S\mathbb{T}^2 = \mathbb{T}^2 \times S^1$ with normalized Liouville probability measure $\mu = (2\pi)^{-3} dx_1\,dx_2\,d\theta$. For $f, g \in C^\infty(S\mathbb{T}^2; \mathbb{C})$, define the correlation function

$$
C_{f,g}(t) := \int_{S\mathbb{T}^2} (f \circ \varphi_t)\,\bar{g}\,d\mu - \left(\int_{S\mathbb{T}^2} f\,d\mu\right)\left(\int_{S\mathbb{T}^2} \bar{g}\,d\mu\right).
$$

**Theorem (Hypothesis-removal check: failure of exponential mixing).**

**Non-decay of fiber-dependent observables.** Because $\theta$ is a first integral of $\varphi_t$, the smooth zero-mean observable $f(x, \theta) = \cos\theta$ satisfies $C_{f,f}(t) = \frac{1}{2}$ for all $t \in \mathbb{R}$, so the geodesic flow on $S\mathbb{T}^2$ is neither ergodic nor mixing.

**Sub-exponential algebraic decay for base observables.** For every nonzero lattice vector $k \in \mathbb{Z}^2 \setminus \{0\}$, the zero-mean base observable $e_k(x, \theta) := e^{i k \cdot x}$ satisfies

$$
C_{e_k, e_k}(t) = \frac{1}{2\pi} \int_0^{2\pi} e^{i t |k| \cos\theta}\,d\theta = J_0(|k| t) = \sqrt{\frac{2}{\pi |k| t}} \cos\!\left(|k| t - \frac{\pi}{4}\right) + O\bigl(t^{-3/2}\bigr)
$$

as $t \to +\infty$, where $J_0$ is the zeroth-order Bessel function of the first kind. Thus even on base observables independent of $\theta$, correlations decay no faster than $t^{-1/2}$ and never exponentially.

## Depends on

- [The geodesic flow on the flat two-torus is not Anosov](flat-torus-geodesic-flow-is-not-anosov.md)
- [Stationary phase asymptotic expansion](../../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Proof depends on

- [The geodesic flow on the flat two-torus is not Anosov](flat-torus-geodesic-flow-is-not-anosov.md)
- [Stationary phase asymptotic expansion](../../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, §1.4, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Springer, 2003, Theorem 7.7.5, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
