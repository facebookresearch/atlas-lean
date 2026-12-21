# Contracted Cartesian Gaussian basis function

For $K \in \mathbb{N}$, angular exponents $l, m, n \in \mathbb{N}$, orbital exponents $\alpha : \{0, \dots, K - 1\} \to \mathbb{R}$, contraction coefficients $c : \{0, \dots, K - 1\} \to \mathbb{R}$, and a centre $A \in \mathbb{R}^3$, the **contracted Cartesian Gaussian basis function** evaluated at $r = (r_0, r_1, r_2) \in \mathbb{R}^3$ is

$$
\chi(r) = \sum_{k=0}^{K-1} c_k\, (r_0 - A_0)^l (r_1 - A_1)^m (r_2 - A_2)^n \exp\bigl(-\alpha_k \lVert r - A \rVert^2\bigr),
$$

with $\lVert \cdot \rVert$ the Euclidean norm on $\mathbb{R}^3$. The definition permits $K = 0$ (the empty sum, identically zero) and arbitrary real $\alpha_k$ and $c_k$.

## Remarks

The source's claims beyond the statement above. Tamayo-Mendoza et al. describe each atomic-centered contracted Gaussian basis function by four parameter groups: exponents $\{\alpha\}$ setting Gaussian widths, contraction coefficients $\{c\}$ weighting the expansion, centre coordinates $A$, and angular-momentum indices $a$ determining the polynomial order (Section 3, "Fully Variational Hartree–Fock", parameters (i)–(iv)). Cao et al. write the radial factors of Slater-type orbitals as $R_n^{\mathrm{STO}}(r) = N r^{n-1} e^{-\zeta r}$ and of spherical Gaussian-type orbitals as $R_n^{\mathrm{GTO}}(r) = N r^{n-1} e^{-\zeta r^2}$, and note that in Cartesian Gaussians the spherical harmonic is replaced by a monomial whose exponent sum $l + m + n$ sets the angular momentum; Slater-type orbitals reproduce nuclear cusps and exponential long-range tails but require numerical molecular integrals, whereas Gaussian primitives permit efficient analytic integral evaluation and a contracted linear combination of primitives imitates a single Slater-type orbital; they also describe N-zeta and polarization basis-set families built from contractions (Appendix A, Eqs. (89)–(90), pp. 134–135).

- [Contracted schwartz](contracted-schwartz.md)
- [Contracted mem H1](contracted-mem-h1.md)
- [Nuclear Attraction integrable](nuclear-attraction-integrable.md)
- [Electron Repulsion integrable](electron-repulsion-integrable.md)
- [Cartesian x sq not angular eigenvector](cartesian-x-sq-not-angular-eigenvector.md)
- [Spherical schwartz of is Homogeneous](spherical-schwartz-of-is-homogeneous.md)
- [Spherical two s not differentiable](spherical-two-s-not-differentiable.md)

## Context

Undergraduate. Gaussian functions replace Slater-type orbitals because their integrals are analytic (Gaussian product theorem), at the price of a missing nuclear cusp; the minimal STO-$n$G bases of small quantum-computing demonstrations are of this form.

## Sources

- Yudong Cao, Jonathan Romero, Jonathan P. Olson, Matthias Degroote, Peter D. Johnson, Mária Kieferová, Ian D. Kivlichan, Tim Menke, Borja Peropadre, Nicolas P. D. Sawaya, Sukin Sim, Libor Veis and Alán Aspuru-Guzik, *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019) 10856–10915, <https://doi.org/10.1021/acs.chemrev.8b00803>; numbers from arXiv:1812.09976v2, Appendix A, Eqs. (88)–(90) and the following discussion of Cartesian Gaussians and contractions. <https://arxiv.org/abs/1812.09976v2>
- Teresa Tamayo-Mendoza, Christoph Kreisbeck, Roland Lindh and Alán Aspuru-Guzik, *Automatic Differentiation in Quantum Chemistry with Applications to Fully Variational Hartree–Fock*, ACS Cent. Sci. 4 (2018) 559–566, <https://doi.org/10.1021/acscentsci.7b00586> (PMC5968443), section 'Fully Variational Hartree–Fock', parameters (i)–(iv).
- Read copies: `arXiv:1812.09976v2` PDF (SHA-256 `ee431d474ac76c568a4ed85d6be6bbed2f34c9e6270c633d391d4f20329f6081`, pp. 134–135) and PMC5968443 HTML (SHA-256 `a351d53f603cab17bb7dd1e538d6b76714601c1c71aa12e72c3ab5bfcab940fd`).
