# The negative spectrum of a squared hyperbolic secant and equality in the Lieb–Thirring bound

Let $1/2 < \gamma < 3/2$, let $r = (\gamma - 1/2)^{-1}$, so that $r > 1$, and let $W_\gamma(x) = (r + 1) \operatorname{sech}^2(r x)$. Every [weak eigenvector](weak-eigenvectors-and-spectral-moments-on-the-line.md) of $W_\gamma$ at a negative energy has the energy $-1$ and is a multiple of $\operatorname{sech}(r x)^{1/r}$. Therefore

$$
M_\gamma(W_\gamma) = 1 = C_\gamma \int_{\mathbb R} W_\gamma^{\gamma + 1/2} .
$$

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)

## Proof depends on

- [One-eigenvector Lieb–Thirring bound on the line](one-eigenvector-bound-on-the-line.md)
- [Integration by parts for two whole-line Sobolev functions](../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/integration-by-parts-for-two-whole-line-sobolev-functions.md)

## Expansion

A good expansion factorizes $-d^2/dx^2 - W_\gamma + 1$ as a product of the first-order operators $-d/dx + \tanh(r x)$ and $d/dx + \tanh(r x)$, and shows that the product in the other order is $-d^2/dx^2 + (r - 1) \operatorname{sech}^2(r x) + 1$.

## Sources

- ATLAS, [One-eigenvector Lieb–Thirring bound on the line](one-eigenvector-bound-on-the-line.md), for the value of the integral. The main result is derived here.
