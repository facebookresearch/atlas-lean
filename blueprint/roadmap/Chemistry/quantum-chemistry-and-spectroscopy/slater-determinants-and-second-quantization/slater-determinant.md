# Slater determinant

A Slater determinant is an antisymmetrized product of one-electron spin-orbitals. The factor $1/\sqrt{N!}$ is part of the definition; the orbitals need not be normalized.

Let $N\geq1$ be an integer and let $X=\mathbb R^3\times\{\uparrow,\downarrow\}$. Write $x_j=(r_j,s_j)$ for the position and spin of electron $j$. Use Lebesgue measure on position, counting measure on spin, and their product $\mu$ on $X$. For an ordered list of complex spin-orbitals $\varphi_1,\ldots,\varphi_N$ in $L^2(X,\mu;\mathbb C)$, define its Slater determinant to be the class in $L^2(X^N,\mu^{\otimes N};\mathbb C)$ represented by

$$
\Phi_\varphi(x_1,\ldots,x_N)=\frac{1}{\sqrt{N!}}\det\!\big[\varphi_i(x_j)\big]_{i,j=1}^N.
$$

Rows index orbitals and columns index electron coordinates. Permuting the electron coordinates by $\sigma$ permutes the columns, multiplying $\Phi_\varphi$ by $\operatorname{sgn}(\sigma)$; in particular, the determinant is antisymmetric. Transposing the matrix gives the equivalent electron-row convention. Choose measurable representatives of the orbitals; the resulting $L^2$ class does not depend on that choice. No orthogonality or normalization is assumed.

## Remarks

Lewin, Lieb and Seiringer use the displayed coordinate determinant for an orthonormal list (§2.4, Eq. (19)). Here the same expression defines $\Phi_\varphi$ for an arbitrary ordered list. The [overlap formula](overlap-of-two-slater-determinants.md) gives the normalization criterion. For determinants indexed by occupied modes of an ordered orthonormal family, see its [occupation-state specialization](overlap-of-two-slater-determinants.md#remarks). For the signed permutation average $\mathcal A$, its projection property and the exclusion principle, see [antisymmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md). In that convention the prefactor on the averaged orbital product is $\sqrt{N!}$, rather than the $1/\sqrt{N!}$ on the determinant above.

**SI convention.** The IUPAC *Green Book* (§2.4, p. 18, note 3) gives $\mathrm{m}^{-3/2}$ for a normalized one-particle wavefunction in three spatial dimensions; the spin wavefunctions have unit one (p. 19). If each orbital is expressed in those units, every term of the displayed determinant is a product of $N$ orbital amplitudes and the factorial is dimensionless, giving $\mathrm{m}^{-3N/2}$ for $\Phi_\varphi$. The latter unit follows from the definition; it is not a normalization condition on the list.

## Context

A Hartree–Fock reference uses one determinant; configuration interaction allows a linear combination of them. A general antisymmetric state need not be a single determinant. In the occupation-number convention of Cao et al. (§2.3), each bit in a basis label specifies whether its spin-orbital is occupied. The label corresponds to a determinant of the occupied orbitals, not to a separate electron for each qubit. Approximating a physical state by one determinant is a modeling choice, not a consequence of this definition.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $p=2$ and complex values.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), applied to the finite orbital-value matrix.

## Proof depends on

- [Tonelli for products](../../../MeasureTheory/integration/products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md), applied to squared orbital magnitudes.

## Expansion

Each term of the determinant is a product of one orbital in each coordinate. Its squared $L^2$ norm is the product of their squared norms by Tonelli, so the finite sum is in $L^2$. Replacing a representative off a null set changes the expression only on a finite union of null coordinate cylinders in the product measure.

## Sources

- M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory* (Springer, 2023), [doi:10.1007/978-3-031-22340-2_3](https://doi.org/10.1007/978-3-031-22340-2_3); [arXiv:1912.10424v4](https://arxiv.org/abs/1912.10424v4), “Notation,” pp. 2–3 (position integral and spin sum), and §2.4, Eq. (19) (coordinate determinant with orbital index on rows).
- E. R. Cohen et al., *Quantities, Units and Symbols in Physical Chemistry* (IUPAC Green Book), 3rd ed., RSC, 2007, [doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889), [§2.4, pp. 18–20](https://iupac.org/wp-content/uploads/2019/05/IUPAC-GB3-2012-2ndPrinting-PDFsearchable.pdf#page=32). See “wavefunction,” note 3, and “spin wavefunction,” note 9, for the unit conventions; §2.4.1, “total wavefunction,” note 18, gives the occupied-orbital determinant.
- Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, *Chemical Reviews* **119** (2019), 10856–10915, [doi:10.1021/acs.chemrev.8b00803](https://doi.org/10.1021/acs.chemrev.8b00803). In [arXiv:1812.09976v2](https://arxiv.org/abs/1812.09976v2), §2.1 describes Hartree–Fock and configuration interaction; §2.3, p. 28, gives the occupation-basis correspondence. Appendix A describes spin-orbitals; Appendix B describes mappings to qubits.
