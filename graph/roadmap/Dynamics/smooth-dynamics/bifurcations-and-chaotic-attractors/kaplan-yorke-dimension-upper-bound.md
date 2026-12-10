# Kaplan–Yorke dimension upper bound (planar case)

The Hausdorff dimension of an ergodic measure of a dissipative planar diffeomorphism with one positive Lyapunov exponent is at most its Kaplan–Yorke dimension.

## Statement

Let $T$ be a $C^2$ diffeomorphism of the [Euclidean plane](../entropy-dimension-and-lyapunov-exponents/euc-plane.md) $\mathbb{R}^2$, that is, a $C^2$ map with a $C^2$ two-sided inverse. Let $K \subseteq \mathbb{R}^2$ be a compact set with $T(K) = K$, and let $\mu$ be an ergodic $T$-invariant Borel probability measure on $\mathbb{R}^2$ with $\mu(\mathbb{R}^2 \setminus K) = 0$. Let $\lambda_1$ and $\lambda_2$ be the $\mu$-integrals of the [upper](../entropy-dimension-and-lyapunov-exponents/lyapunov-upper-at.md) and the [lower](../entropy-dimension-and-lyapunov-exponents/lyapunov-lower-at.md) Lyapunov exponent of $T$, and suppose $\lambda_1 > 0 > \lambda_2$ and $\lambda_1 + \lambda_2 < 0$, so that the [Kaplan–Yorke dimension](kaplan-yorke-lyapunov-dimension.md) of $(\lambda_1, \lambda_2)$ is $D_{\mathrm{KY}} = 1 + \lambda_1 / |\lambda_2|$. Write $\dim(\mu)$ for the [Hausdorff dimension of $\mu$](../entropy-dimension-and-lyapunov-exponents/dim-measure.md).

Then

$$
\dim(\mu) \le 1 + \frac{\lambda_1}{|\lambda_2|}.
$$

## Proof idea

[Young's entropy–dimension–Lyapunov formula](../entropy-dimension-and-lyapunov-exponents/entropy-dimension-lyapunov.md) gives $\dim(\mu) = h_\mu(T)\left(\frac{1}{\lambda_1} + \frac{1}{|\lambda_2|}\right)$, and the [Margulis–Ruelle inequality](../entropy-dimension-and-lyapunov-exponents/margulis-ruelle.md) gives $h_\mu(T) \le \lambda_1$, so $\dim(\mu) \le 1 + \lambda_1 / |\lambda_2|$.

## Depends on

- [Kaplan–Yorke (Lyapunov) dimension](kaplan-yorke-lyapunov-dimension.md)
- [Euclidean plane](../entropy-dimension-and-lyapunov-exponents/euc-plane.md)
- [Hausdorff dimension of a measure](../entropy-dimension-and-lyapunov-exponents/dim-measure.md)
- [Upper Lyapunov exponent](../entropy-dimension-and-lyapunov-exponents/lyapunov-upper-at.md)
- [Lower Lyapunov exponent](../entropy-dimension-and-lyapunov-exponents/lyapunov-lower-at.md)

## Proof depends on

- [Young's entropy–dimension–Lyapunov formula (planar case)](../entropy-dimension-and-lyapunov-exponents/entropy-dimension-lyapunov.md)
- [Margulis–Ruelle inequality (planar case)](../entropy-dimension-and-lyapunov-exponents/margulis-ruelle.md)

## Related topics

- [Equality in the Kaplan–Yorke bound when the entropy equals the positive exponent (planar case)](kaplan-yorke-dimension-equality-planar.md)

## Sources

- L.-S. Young, ["Dimension, entropy and Lyapunov exponents"](https://doi.org/10.1017/S0143385700009615), *Ergodic Theory and Dynamical Systems* 2 (1982), no. 1, 109–124, Main Theorem (p. 110, proved as Theorem 3.1) and Corollary 4.5 (p. 122) (the formula $\dim(\mu) = h_\mu(T)(1/\lambda_1 + 1/|\lambda_2|)$), stated for a $C^2$ diffeomorphism of a compact surface.
- D. Ruelle, ["An inequality for the entropy of differentiable maps"](https://doi.org/10.1007/BF02584795), *Boletim da Sociedade Brasileira de Matemática* 9 (1978), 83–87 (the inequality $h_\mu(T) \le \lambda_1$).
