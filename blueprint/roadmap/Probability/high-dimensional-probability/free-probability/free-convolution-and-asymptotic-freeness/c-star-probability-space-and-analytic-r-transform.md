# $C^*$-probability space and Voiculescu's analytic $R$-transform

A $C^*$-probability space is defined as a unital $C^*$-algebra with a state $(A, \varphi)$, and Voiculescu's analytic $R$-transform of a compactly supported law $\mu$ is defined by inverting its Cauchy transform $G_\mu$.

A **$C^*$-probability space** $(A, \varphi)$ consists of a unital $C^*$-algebra $A$ and a state $\varphi : A \to \mathbb{C}$ (linear, positive, $\varphi(1) = 1$). Every self-adjoint element $a = a^* \in A$ has a unique compactly supported Borel probability measure $\mu_a$ on $\mathbb{R}$ (supported in $[-\|a\|, \|a\|]$) such that $\varphi(a^n) = \int_{\mathbb{R}} x^n\, d\mu_a(x)$ for all $n \ge 0$. Its **Cauchy transform** is $G_\mu(z) = \int_{\mathbb{R}} (z - x)^{-1}\, d\mu(x) = -m_\mu(z)$ for $z \in \mathbb{C} \setminus \operatorname{supp}(\mu)$ (expanding as $G_\mu(z) = \sum_{n=0}^\infty m_n z^{-n-1}$ for $|z| > \|a\|$). Because $G_\mu(z) = z^{-1} + O(|z|^{-2})$ as $|z| \to \infty$, $G_\mu$ admits a holomorphic compositional inverse $K_\mu = G_\mu^{\langle -1 \rangle}$ on a punctured disk $0 < |w| < \delta$, and Voiculescu's **analytic $R$-transform** is defined by

$$
R_\mu(w) := G_\mu^{\langle -1 \rangle}(w) - \frac{1}{w} = \sum_{n=1}^{\infty} \kappa_n(\mu)\, w^{n-1},
$$

whose Taylor coefficients are the free cumulants $\kappa_n(\mu)$.

## Depends on

- [Free independence](../is-freely-independent.md)
- [Free cumulants of a moment sequence](../free-cumulant.md)
- [The R-transform](../r-transform.md)
- [Stieltjes transform, Stieltjes–Perron inversion, and weak-convergence criterion](../../wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Free cumulants of a moment sequence](../free-cumulant.md)
- [The R-transform](../r-transform.md)
- [Stieltjes transform, Stieltjes–Perron inversion, and weak-convergence criterion](../../wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511735127), Lecture 1, Definition 1.6 and Lecture 12, Theorem 12.7.
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 3, Section 3.1, Theorem 3.1.12.
