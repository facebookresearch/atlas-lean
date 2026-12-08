# Unitarity of the Bargmann transform

For every $d \ge 1$, the Bargmann transform $\mathcal{B} \colon L^2(\mathbb{R}^d) \to \mathcal{F}^2(\mathbb{C}^d)$ is a unitary isomorphism that maps the $L^2$-normalized Hermite functions onto the orthonormal monomial basis of $\mathcal{F}^2(\mathbb{C}^d)$ and intertwines time-frequency shifts with Bargmann–Fock Weyl translations.

Specifically, for all $f, g \in L^2(\mathbb{R}^d)$,

$$
\langle \mathcal{B} f, \mathcal{B} g \rangle_{\mathcal{F}^2(\mathbb{C}^d)} = \langle f, g \rangle_{L^2(\mathbb{R}^d)},
$$

and $\mathcal{B}(L^2(\mathbb{R}^d)) = \mathcal{F}^2(\mathbb{C}^d)$. On the $L^2$-normalized multi-dimensional Hermite functions $h_\alpha(t) = \prod_{j=1}^d h_{\alpha_j}(t_j)$ (generated from $h_0(t) = 2^{1/4} e^{-\pi t^2}$ via the creation operator $(2\pi t - \frac{d}{dt})/\sqrt{4\pi}$), the transform satisfies $\mathcal{B} h_\alpha = e_\alpha$, proving surjectivity because $\{e_\alpha\}_{\alpha \in \mathbb{N}^d}$ is an orthonormal basis of $\mathcal{F}^2(\mathbb{C}^d)$.

For any $u, \eta \in \mathbb{R}^d$ and $w_0 = u + i\eta \in \mathbb{C}^d$, the Bargmann transform intertwines the time-frequency shift $\pi(u, -\eta) = M_{-\eta} T_u$ with the unitary Fock-space Weyl translation via

$$
\mathcal{B}\bigl(M_{-\eta} T_u f\bigr)(z) = e^{-\pi i \langle u, \eta \rangle}\,e^{\pi z \cdot \overline{w_0} - \frac{\pi}{2}|w_0|^2}\,(\mathcal{B} f)(z - w_0)
$$

for all $z \in \mathbb{C}^d$.

## Depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](bargmann-transform-and-gaussian-stft.md)
- [Segal–Bargmann–Fock space](segal-bargmann-fock-space.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Translation, modulation, and time-frequency shift operators](time-frequency-shift-operators.md)

## Proof depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](bargmann-transform-and-gaussian-stft.md)
- [Segal–Bargmann–Fock space](segal-bargmann-fock-space.md)
- [Moyal orthogonality relation for the Short-Time Fourier Transform](moyal-orthogonality-relation.md)
- [Fourier transform of a Gaussian on a real inner product space](gaussian-fourier-transform.md)
- [Normalized Fock monomials are orthonormal standard basis vectors](../../complex-analysis/analytic-function-spaces/fock-space/fock-monomial-orthonormal.md)

## Sources

- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform, Part I*, Comm. Pure Appl. Math. 14 (1961), 187–214, §2, Theorem 1, [doi:10.1002/cpa.3160140303](https://doi.org/10.1002/cpa.3160140303).
- G. B. Folland, *Harmonic Analysis in Phase Space*, Annals of Mathematics Studies 122, Princeton University Press, 1989, Chapter 1, §1.6, Theorem 1.63, [doi:10.1515/9781400882427](https://doi.org/10.1515/9781400882427).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 3, §3.4, Theorem 3.4.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
