# Voiculescu's analytic $R$-transform

The analytic $R$-transform of a compactly supported probability measure $\mu$ on $\mathbb{R}$ is defined by inverting its Cauchy transform $G_\mu$.

Let $\mu$ be a compactly supported Borel probability measure on $\mathbb{R}$. Its **Cauchy transform** is $G_\mu(z) = \int_{\mathbb{R}} (z - x)^{-1}\, d\mu(x) = -m_\mu(z)$ for $z \in \mathbb{C} \setminus \operatorname{supp}(\mu)$. Because $G_\mu(z) = z^{-1} + O(|z|^{-2})$ as $|z| \to \infty$, $G_\mu$ admits a holomorphic compositional inverse $K_\mu = G_\mu^{\langle -1 \rangle}$ on a punctured disk $0 < |w| < \delta$, and Voiculescu's **analytic $R$-transform** is defined by

$$
R_\mu(w) := G_\mu^{\langle -1 \rangle}(w) - \frac{1}{w}.
$$

## Depends on

- [Stieltjes transform of a probability measure](../../wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../../wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 5, Section 5.3, Definition 5.3.22 and Lemma 5.3.24.
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 3, Section 3.1.
