# Ledrappier's Lyapunov dimension upper bound

The Hausdorff dimension of an ergodic invariant measure of a $C^2$ diffeomorphism of a compact manifold is at most the Kaplan–Yorke dimension of its Lyapunov spectrum.

## Statement

Let $M$ be a compact smooth Riemannian manifold of dimension $d \ge 2$, let $f : M \to M$ be a $C^2$ diffeomorphism, and let $\mu$ be an ergodic $f$-invariant Borel probability measure with [Lyapunov spectrum](lyapunov-spectrum-of-a-smooth-dynamical-system.md) $\lambda_1 \ge \cdots \ge \lambda_d$. Then the [Hausdorff dimension](../entropy-dimension-and-lyapunov-exponents/dim-measure.md) of $\mu$, for the Riemannian distance, satisfies

$$
\dim_H(\mu) \le D_{\mathrm{KY}}(\lambda_1, \dots, \lambda_d),
$$

where $D_{\mathrm{KY}}$ is the [Kaplan–Yorke dimension](kaplan-yorke-lyapunov-dimension.md).

## Proof idea

Ledrappier covers Pesin regular sets by dynamical ellipsoids scaled by the singular values $\sigma_k(Df^n)$ and bounds the exponent of these covers by $D_{\mathrm{KY}}$.

## Depends on

- [Kaplan–Yorke (Lyapunov) dimension](kaplan-yorke-lyapunov-dimension.md)
- [Lyapunov spectrum of a smooth dynamical system](lyapunov-spectrum-of-a-smooth-dynamical-system.md)
- [Hausdorff dimension of a measure](../entropy-dimension-and-lyapunov-exponents/dim-measure.md)

## Sources

- F. Ledrappier, ["Some relations between dimension and Lyapounov exponents"](https://doi.org/10.1007/BF01208896), *Communications in Mathematical Physics* 81 (1981), no. 2, 229–238, Theorem 1.
