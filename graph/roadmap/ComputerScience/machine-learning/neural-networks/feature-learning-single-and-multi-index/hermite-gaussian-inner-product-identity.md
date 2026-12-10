# Gaussian Hermite inner-product identity

For standard Gaussian $x \sim \mathcal{N}(0, I_d)$ and unit vectors $u, v \in \mathbb{S}^{d-1}$, the covariance between probabilists' Hermite polynomials evaluated at $\langle x, u \rangle$ and $\langle x, v \rangle$ satisfies the exact Mehler-type identity $\mathbb{E}[h_j(\langle x, u \rangle) h_k(\langle x, v \rangle)] = j! \, \delta_{jk} \langle u, v \rangle^j$.

Let $d \ge 1$, let $x \sim \mathcal{N}(0, I_d)$, let $u, v \in \mathbb{S}^{d-1}$ be unit vectors with inner product $\rho = \langle u, v \rangle \in [-1, 1]$, and let $j, k \in \mathbb{N}$. Then the random variables $Z_1 = \langle x, u \rangle$ and $Z_2 = \langle x, v \rangle$ are jointly centered Gaussian with $\operatorname{Var}(Z_1) = \operatorname{Var}(Z_2) = 1$ and $\operatorname{Cov}(Z_1, Z_2) = \rho$, and the probabilists' Hermite polynomials satisfy

$$
\mathbb{E}\bigl[h_j(\langle x, u \rangle) \, h_k(\langle x, v \rangle)\bigr] = j! \, \delta_{jk} \, \langle u, v \rangle^j.
$$

For $\phi \in L^2(\mathcal{N}(0, 1))$ with Hermite coefficients $c_k(\phi) = \mathbb{E}[\phi(Z) h_k(Z)]$,

$$
\mathbb{E}_{x \sim \mathcal{N}(0, I_d)}\bigl[\phi(\langle x, u \rangle) \, \phi(\langle x, v \rangle)\bigr] = \sum_{k=0}^\infty \frac{c_k(\phi)^2}{k!} \langle u, v \rangle^k
$$

(Damian–Nichani–Ge–Lee, Appendix B.5).

The identity follows by matching coefficients of $s^j t^k / (j! k!)$ in the exponential generating function $\mathbb{E}[e^{s Z_1 - s^2/2} e^{t Z_2 - t^2/2}] = e^{\rho s t} = \sum_{k=0}^\infty \frac{(\rho s t)^k}{k!}$.

## Depends on

- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Hermite expansion of the Gaussian likelihood ratio](../../../../Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/hermite-expansion-of-likelihood-ratio.md)

## Sources

- S. Janson, *Gaussian Hilbert Spaces*, Cambridge University Press (1997), Theorem 3.9 and Chapter 3. <https://doi.org/10.1017/CBO9780511526169>
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Chapter 11, Section 11.2. <https://doi.org/10.1017/CBO9781139814782>
- A. Damian, E. Nichani, R. Ge, and J. D. Lee, *Smoothing the landscape boosts the signal for SGD: optimal sample complexity for learning single index models*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), 752–784, Appendix B.5. <https://doi.org/10.52202/075280-0035>
