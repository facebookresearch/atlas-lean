# Segal–Bargmann–Fock space

For $d \ge 1$, the Segal–Bargmann–Fock space $\mathcal{F}^2(\mathbb{C}^d)$ is the reproducing-kernel Hilbert space of entire functions on $\mathbb{C}^d$ that are square-integrable against the phase-space Gaussian weight $e^{-\pi |z|^2}\,dz$, matching the $2\pi$-normalized Fourier convention.

Let $dz$ denote $2d$-dimensional Lebesgue measure on $\mathbb{C}^d \cong \mathbb{R}^{2d}$, and write $|z|^2 = \sum_{j=1}^d |z_j|^2$ and $z \cdot \bar{w} = \sum_{j=1}^d z_j \overline{w_j}$. The Segal–Bargmann–Fock space is

$$
\mathcal{F}^2(\mathbb{C}^d) = \left\{ F \colon \mathbb{C}^d \to \mathbb{C} \text{ entire} : \|F\|_{\mathcal{F}^2}^2 = \int_{\mathbb{C}^d} |F(z)|^2\,e^{-\pi |z|^2}\,dz < \infty \right\},
$$

equipped with the inner product $\langle F, G \rangle_{\mathcal{F}^2} = \int_{\mathbb{C}^d} F(z)\overline{G(z)} e^{-\pi |z|^2}\,dz$. The normalized monomials

$$
e_\alpha(z) = \left(\frac{\pi^{|\alpha|}}{\alpha!}\right)^{1/2} z^\alpha, \qquad \alpha \in \mathbb{N}^d,
$$

form an orthonormal basis of $\mathcal{F}^2(\mathbb{C}^d)$. Point evaluation at $w \in \mathbb{C}^d$ is bounded with $|F(w)| \le e^{\pi |w|^2 / 2} \|F\|_{\mathcal{F}^2}$ and reproducing kernel $K_w(z) = e^{\pi z \cdot \bar{w}}$ satisfying $F(w) = \langle F, K_w \rangle_{\mathcal{F}^2}$.

In dimension $d = 1$, the rescaling $(U F)(\zeta) = F(\zeta / \sqrt{\pi})$ defines a unitary isomorphism from $\mathcal{F}^2(\mathbb{C})$ onto the standard-weight Fock space with Taylor-coefficient norm $\sum_{n=0}^\infty n! |c_n|^2$ and reproducing kernel $e^{\zeta \bar{\eta}}$.

## Depends on

- [Reproducing kernel of the Fock space](../../complex-analysis/analytic-function-spaces/fock-space/fock-kernel.md)
- [Normalized Fock monomials are orthonormal standard basis vectors](../../complex-analysis/analytic-function-spaces/fock-space/fock-monomial-orthonormal.md)

## Proof depends on

- [Reproducing property of the Fock kernel](../../complex-analysis/analytic-function-spaces/fock-space/fock-eval-clm-apply.md)
- [Pointwise bound for Fock-space functions](../../complex-analysis/analytic-function-spaces/fock-space/norm-fock-eval-le.md)
- [Normalized Fock monomials are orthonormal standard basis vectors](../../complex-analysis/analytic-function-spaces/fock-space/fock-monomial-orthonormal.md)

## Sources

- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform, Part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, §1, [doi:10.1002/cpa.3160140303](https://doi.org/10.1002/cpa.3160140303).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.6, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.4, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
