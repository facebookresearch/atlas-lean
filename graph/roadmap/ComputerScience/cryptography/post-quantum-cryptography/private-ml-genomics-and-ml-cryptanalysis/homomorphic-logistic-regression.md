# Homomorphic logistic regression via polynomial sigmoid approximation

Replacing the logistic sigmoid $\sigma(z) = (1 + e^{-z})^{-1}$ with its odd degree-$d$ minimax or least-squares polynomial approximation $P_d(z)$ on $[-B, B]$ achieves uniform approximation error $O(\rho^{-d})$ while enabling encrypted gradient-descent training over CKKS with multiplicative depth $O(T \log d)$ for $T$ iterations.

Consider binary logistic regression on $N$ labeled examples $\{(x_i, y_i)\}_{i=1}^N \subset \mathbb{R}^p \times \{-1, +1\}$ minimizing the empirical negative log-likelihood

$$
\mathcal{L}(w) = \frac{1}{N} \sum_{i=1}^{N} \log\!\left(1 + e^{-y_i \langle w, x_i \rangle}\right) + \frac{\lambda}{2} \|w\|_2^2,
$$

whose gradient update $w^{(t+1)} = (1 - \eta \lambda) w^{(t)} + \frac{\eta}{N} \sum_{i=1}^N \sigma(-y_i \langle w^{(t)}, x_i \rangle)\, y_i x_i$ involves the non-polynomial logistic sigmoid $\sigma(z) = (1 + e^{-z})^{-1}$.

1. **Polynomial approximation of the sigmoid:** Because $\sigma(z) - \frac{1}{2}$ is odd and analytic on the strip $|\operatorname{Im}(z)| < \pi$, for any interval $[-B, B]$ ($B > 0$), the best uniform (Chebyshev/minimax) odd polynomial approximation $P_d(z) = \frac{1}{2} + \sum_{k=0}^{(d-1)/2} c_{2k+1} z^{2k+1}$ of odd degree $d$ satisfies an exponentially decaying sup-norm error bound

$$
\sup_{z \in [-B, B]} \left| \sigma(z) - P_d(z) \right| \le C(B)\, \rho(B)^{-d},
$$

where $\rho(B) = \frac{\pi}{B} + \sqrt{1 + \frac{\pi^2}{B^2}} > 1$ (by Bernstein's ellipse theorem applied to the strip of analyticity $|\operatorname{Im}(z)| < \pi$).
2. **Encrypted gradient-descent evaluation:** Evaluating $P_d$ via Paterson–Stockmeyer / baby-step giant-step requires multiplicative depth $\lceil \log_2 d \rceil + 1$ per iteration. Under CKKS approximate homomorphic encryption (with SIMD slot packing across samples and features), $T$ encrypted Nesterov/gradient-descent iterations evaluate in total multiplicative depth $T(\lceil \log_2 d \rceil + 2)$ with bounded aggregate approximation perturbation whenever $|y_i \langle w^{(t)}, x_i \rangle| \le B$ along the trajectory.

## Depends on

- [CKKS ciphertexts and approximate decryption](../../public-key/homomorphic-encryption/approximate-homomorphic-encryption-ckks/ckks-ciphertexts.md)
- [Polynomial neural networks for homomorphic inference](../../privacy-preserving-machine-learning/encrypted-inference/he-compatible-polynomial-networks.md)

## Proof depends on

- [CKKS ciphertexts and approximate decryption](../../public-key/homomorphic-encryption/approximate-homomorphic-encryption-ckks/ckks-ciphertexts.md)

## Expansion

Break down into: (1) analyticity of $\sigma(z) = (1 + e^{-z})^{-1}$ on the strip $|\operatorname{Im}(z)| < \pi$ (poles at $\pm i\pi$) and Bernstein's ellipse theorem giving $\rho(B) = \pi/B + \sqrt{1 + \pi^2/B^2}$; (2) odd symmetry ensuring even-degree terms vanish beyond the constant $1/2$; (3) perturbed gradient-descent convergence bound under bounded gradient error $\varepsilon_d = \sup_{[-B, B]} |\sigma - P_d|$ and CKKS rounding noise.

## Sources

- A. Kim, Y. Song, M. Kim, K. Lee, and J. H. Cheon, "Logistic regression model training based on the approximate homomorphic encryption", *BMC Medical Genomics* **11** (2018), Article 83, [doi:10.1186/s12920-018-0401-7](https://doi.org/10.1186/s12920-018-0401-7).
- H. Chen, R. Gilad-Bachrach, K. Han, Z. Huang, A. Jalali, K. Laine, and K. Lauter, "Logistic regression over encrypted data from fully homomorphic encryption", *BMC Medical Genomics* **11** (2018), Article 81, [doi:10.1186/s12920-018-0397-z](https://doi.org/10.1186/s12920-018-0397-z).
