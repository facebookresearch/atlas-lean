# Correlational statistical query lower bound for single-index models

Any correlational statistical query (CSQ) algorithm making $q$ queries to learn the single-index class $\mathcal{F}_\sigma = \{\sigma(w \cdot x) : w \in \mathbb{S}^{d-1}\}$, where $\sigma$ has information exponent $k^*$, requires query tolerance $\tau \lesssim (\log(q d) / d)^{k^*/4}$ to output $f \in \mathcal{F}_\sigma$ with population loss less than $1/2$.

Let $d \ge 2$ and let $x \sim \mathcal{N}(0, I_d)$. A **correlational statistical query (CSQ)** with tolerance $\tau > 0$ specifies a query function $h \in L^2(\mathcal{N}(0, I_d))$ with $\|h\|_{L^2} \le 1$ and receives any $v \in \mathbb{R}$ satisfying $|v - \mathbb{E}[y \, h(x)]| \le \tau$.

1. **Single-index CSQ lower bound (Damian–Nichani–Ge–Lee Theorem 2).** Let $\sigma$ be a link function with $\mathbb{E}_{z \sim \mathcal{N}(0, 1)}[\sigma(z)^2] = 1$ that is differentiable with $|\sigma'(z)| \le C_1 (1 + z^2)^{C_2}$ for some constants $C_1, C_2$ (Assumption 1 of the source), with information exponent $k^* \ge 1$, and consider $\mathcal{F}_\sigma = \{\sigma(w \cdot x) : w \in \mathbb{S}^{d-1}\}$. Any CSQ algorithm using $q$ queries requires tolerance

$$
\tau \lesssim \left(\frac{\log(q d)}{d}\right)^{k^* / 4}
$$

to output a predictor $f \in \mathcal{F}_\sigma$ with population correlation loss $\mathbb{E}[1 - f(x) \, y] < 1/2$ (Section 3.2 of the source).
2. **Degree-$p$ polynomial CSQ lower bound (Damian–Lee–Soltanolkotabi Theorem 2 and Section 5.2).** For every integer $p \ge 0$, there exists a class $\mathcal{F}_p$ of degree-$p$ single-index polynomials such that any CSQ learner using $q$ queries requires tolerance $\tau \le \log^{p/4}(q d) / d^{p/4}$ to output $f \in \mathcal{F}_p$ with $L^2$ loss at most $1$.

## Depends on

- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)
- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)

## Proof depends on

- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)

## Sources

- A. Damian, E. Nichani, R. Ge, and J. D. Lee, *Smoothing the landscape boosts the signal for SGD: optimal sample complexity for learning single index models*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), 752–784, Theorem 2. <https://doi.org/10.52202/075280-0035>
- A. Damian, J. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Theorem 2 and Section 5.2. <https://proceedings.mlr.press/v178/damian22a.html>
