# Contracted Gaussian basis function

A contracted Cartesian Gaussian basis function is a fixed linear combination of Gaussian primitives sharing one centre and one angular part.

The unnormalized primitive Cartesian Gaussian with exponent $\alpha \in \mathbb R$, centre $A \in \mathbb R^3$ and angular exponents $(l, m, n) \in \mathbb N^3$ is

$$
g(r;\alpha,A,l,m,n) = (r - A)_1^{\,l}\,(r - A)_2^{\,m}\,(r - A)_3^{\,n}\;e^{-\alpha\|r - A\|^2}, \qquad r \in \mathbb R^3,
$$

with $\|\cdot\|$ the Euclidean norm, and the Cartesian shell degree is $L = l + m + n$. For $K \in \mathbb N$ primitives with exponents $\alpha_k$ and real contraction coefficients $c_k$, $k = 1, \dots, K$, the **contracted Cartesian Gaussian** with centre $A$ and angular exponents $(l, m, n)$ is

$$
\chi(r) = \sum_{k=1}^{K} c_k\, g(r;\alpha_k,A,l,m,n).
$$

The definition allows $K = 0$, repeated exponents and arbitrary real exponents and coefficients; for tabulated coefficients $d_k$ multiplying normalized primitives with normalization factors $N_k$, take $c_k = d_k N_k$.

## Related topics

- [Contracted Schwartz](contracted-schwartz.md): for positive exponents a contraction is a Schwartz function.
- [Contracted mem H1](contracted-mem-h1.md): for positive exponents a contraction lies in $H^1(\mathbb R^3)$.
- [Nuclear attraction integrable](nuclear-attraction-integrable.md): the nuclear-attraction integrals of contractions converge absolutely.
- [Electron repulsion integrable](electron-repulsion-integrable.md): the electron-repulsion integrals of contractions converge absolutely.
- [Contracted linear](contracted-linear.md): a contraction is linear in its coefficients.
- [Contracted at center](contracted-at-center.md): a contraction vanishes at its centre when $L > 0$.
- [Contracted inversion](contracted-inversion.md): inversion about the centre multiplies a contraction by $(-1)^L$.
- [Cartesian x sq not angular eigenvector](cartesian-x-sq-not-angular-eigenvector.md): the shell degree labels a Cartesian monomial, not an angular-momentum eigenstate; $x^2$ times a Gaussian is not an eigenvector.
- [Cartesian shell card](cartesian-shell-card.md): the number of Cartesian triples of degree $L$ is $(L+1)(L+2)/2$.
- [Spherical Schwartz of is homogeneous](spherical-schwartz-of-is-homogeneous.md): spherical Gaussian-type orbitals, a radial factor times a homogeneous angular factor, extend to Schwartz functions when the radial power exceeds the degree by an even number.
- [Spherical two s not differentiable](spherical-two-s-not-differentiable.md): the $2s$ factor is not differentiable at the centre, so that extension fails in general.

## Sources

- Yudong Cao, Jonathan Romero, Jonathan P. Olson, Matthias Degroote, Peter D. Johnson, Mária Kieferová, Ian D. Kivlichan, Tim Menke, Borja Peropadre, Nicolas P. D. Sawaya, Sukin Sim, Libor Veis and Alán Aspuru-Guzik, *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019) 10856–10915, <https://doi.org/10.1021/acs.chemrev.8b00803>; numbers from arXiv:1812.09976v2, Appendix A, Eqs. (88)–(90) and the following discussion of Cartesian Gaussians and contractions. <https://arxiv.org/abs/1812.09976v2>
- Teresa Tamayo-Mendoza, Christoph Kreisbeck, Roland Lindh and Alán Aspuru-Guzik, *Automatic Differentiation in Quantum Chemistry with Applications to Fully Variational Hartree–Fock*, ACS Cent. Sci. 4 (2018) 559–566, <https://doi.org/10.1021/acscentsci.7b00586> (PMC5968443), section 'Fully Variational Hartree–Fock', parameters (i)–(iv).
