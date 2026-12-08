# Hermite expansion and information exponent of a link function

The information exponent $k^*$ of a rotationally invariant population loss $\varphi(m)$ is the order of its first nonvanishing derivative at the equator $m = 0$, and for a Gaussian single-index link $\phi \in L^2(\mathcal{N}(0, 1))$ whose correlation loss lies in $C^{k^* + 1}([-1, 1])$, it equals the index of the lowest nonzero nonconstant Hermite coefficient.

1. **Population-loss definition (Ben Arous–Gheissari–Jagannath Definition 1.2).** A population loss $\Phi(\theta) = \varphi(\langle \theta, \theta^* \rangle)$ on $\mathbb{S}^{d-1}$ has **information exponent $k \ge 1$** if $\varphi \in C^{k+1}([-1, 1])$ and there exist constants $c, C > 0$ such that

$$
\frac{d^\ell \varphi}{dm^\ell}(0) = 0 \; (1 \le \ell < k), \qquad \frac{d^k \varphi}{dm^k}(0) \le -c < 0, \qquad \left\|\frac{d^{k+1} \varphi}{dm^{k+1}}\right\|_\infty \le C.
$$

2. **Gaussian Hermite characterization (Damian–Nichani–Ge–Lee Section 3.3, Definition 4).** Expanding a nonconstant link function $\phi \in L^2(\gamma_1)$ in probabilists' Hermite polynomials $h_k(z) = (-1)^k e^{z^2/2} \frac{d^k}{dz^k} e^{-z^2/2}$ as $\phi(z) = \sum_{k=0}^\infty \frac{c_k}{k!} h_k(z)$ with $c_k = \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\phi(Z) h_k(Z)]$, the **Hermite information exponent** is

$$
k^*(\phi) = \min\bigl\{k \ge 1 : c_k \ne 0\bigr\},
$$

which coincides with Definition 1.2 whenever the resulting squared-loss profile $\varphi(m)$ belongs to $C^{k^* + 1}([-1, 1])$. For example, odd monotone links such as $\tanh(z)$ as well as ReLU ($\max(z, 0)$, which is non-odd yet satisfies $c_1 > 0$) have $k^* = 1$, symmetric quadratic links such as $z^2 - 1$ have $k^* = 2$, and the $k$-th Hermite polynomial $h_k$ has $k^* = k$.

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Hermite expansion of the Gaussian likelihood ratio](../../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/hermite-expansion-of-likelihood-ratio.md)

## Proof depends on

- [Hermite expansion of the Gaussian likelihood ratio](../../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/hermite-expansion-of-likelihood-ratio.md)

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Definition 1.2 and Section 2. <https://jmlr.org/papers/v22/20-1288.html>
- A. Damian, E. Nichani, R. Ge, and J. D. Lee, *Smoothing the landscape boosts the signal for SGD: optimal sample complexity for learning single index models*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), 752–784, Section 3.3, Definition 4. <https://doi.org/10.52202/075280-0035>
