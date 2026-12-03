# Mutual information of the Gaussian channel as a difference of entropies

Let $N > 0$, let $Z$ be a real random variable with law $\mathcal N(0, N)$, and let $X$ be a real random variable independent of $Z$.
Then

$$I(X; X + Z) = h(X + Z) - h(Z), \qquad h(Z) = \tfrac12 \log(2\pi e N),$$

where $h$ is the differential entropy and $I$ the mutual information, in the same logarithm base; both sides may be $+\infty$.

## Remarks

In the source (Polyanskiy and Wu), Theorem 3.4(d) gives $I(X; Y) = h(X) - h(X \mid Y)$ when $X$ has a density and a conditional
density given $Y$, provided $h(X \mid Y) < \infty$; with the two variables exchanged, as the source does in Examples 3.2 and 3.3,
$I(X; Y) = h(Y) - h(Y \mid X)$ when $Y$ has a density and a conditional density given $X$, provided $h(Y \mid X) < \infty$. For $Y = X + Z$, the conditional law of $Y$
given $X = x$ is $\mathcal N(x, N)$, and $h(Y \mid X) = h(Y - X \mid X) = h(Z \mid X) = h(Z)$ by the shift invariance of the differential
entropy and the independence of $X$ and $Z$ (Example 3.2); $h(Z) = \tfrac12 \log(2\pi e N)$ is the entropy formula (2.17) for normal laws.
Example 3.3 writes $I(X; X + Z) = h(X + Z) - h(Z)$ for the AWGN channel and, for $X$ with law $\mathcal N(0, P)$, evaluates it to
$\tfrac12 \log(1 + P/N)$.

In bits, $h(Z) = \tfrac12 \log_2(2\pi e N)$. This identity is a step of the classical proof of the
[capacity of the scalar additive Gaussian noise channel](capacity-of-the-scalar-additive-gaussian-noise-channel.md).

## Depends on

- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Differential entropy](../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/differential-entropy.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025 (author draft),
  Section 2.3, (2.17); Section 3.2, Theorem 3.4(d); Section 3.3, Examples 3.2 and 3.3. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
