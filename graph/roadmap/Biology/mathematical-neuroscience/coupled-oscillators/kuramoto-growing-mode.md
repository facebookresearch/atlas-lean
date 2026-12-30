# A growing first mode above the Kuramoto threshold

Let $g$ be an even, continuous probability density on $\mathbb R$, strictly decreasing on $[0,\infty)$. Set $K_c=2/(\pi g(0))$. For $0<K\le K_c$ the first-mode operator $T_1$ has no eigenvalues. For every $K>K_c$ it has a positive real eigenvalue $\lambda$ satisfying

$$
\int_{\mathbb R}\frac{\lambda}{\lambda^2+\omega^2}g(\omega)\,d\omega=\frac{2}{K}.
$$

In particular the linearization of the continuum model at incoherence is unstable: starting its first mode at $q_\lambda(\omega)=1/(\lambda-i\omega)$ gives the growing solution $e^{\lambda t}q_\lambda$ with nonzero, exponentially growing mean. This is instability of the linearized order parameter, not an assertion about convergence under the nonlinear flow.

## Depends on

- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)
- [Kuramoto moment hierarchy and linearization at incoherence](kuramoto-moment-hierarchy.md)

## Proof depends on

- [Continuous spectrum and eigenvalue equation](kuramoto-first-mode-spectrum.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), Theorem 1.1 and the attribution to Strogatz and Mirollo following it, proof of Proposition 3.2, (3.15), Lemma 3.4, Theorem 3.5 and the even unimodal case through Corollary 3.6.
