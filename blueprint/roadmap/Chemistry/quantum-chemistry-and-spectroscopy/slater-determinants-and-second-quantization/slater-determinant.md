# Slater determinant

A Slater determinant is an antisymmetrized product of one-electron spin-orbitals. The factor $1/\sqrt{N!}$ is part of the definition, not a promise that arbitrary input orbitals give a unit vector.

Let $N\geq1$ be an integer and let $X=\mathbb R^3\times\{\uparrow,\downarrow\}$. Write $x_j=(r_j,s_j)$ for the position and spin of electron $j$. Use Lebesgue measure on position, counting measure on spin, and their product $\mu$ on $X$. For an ordered list of complex spin-orbitals $\varphi_1,\ldots,\varphi_N$ in $L^2(X,\mu;\mathbb C)$, define its Slater determinant to be the class in $L^2(X^N,\mu^{\otimes N};\mathbb C)$ represented by

$$
\Phi_\varphi(x_1,\ldots,x_N)=\frac{1}{\sqrt{N!}}\det\!\big[\varphi_i(x_j)\big]_{i,j=1}^N.
$$

Rows index orbitals and columns index electron coordinates. Transposing the matrix gives the equivalent electron-row convention. Choose measurable representatives of the orbitals; the resulting $L^2$ class does not depend on that choice. No orthogonality or normalization is assumed.

## Remarks

Exchanging two electron coordinates exchanges two columns and reverses the sign. In the [antisymmetrizer convention](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md), let $S_N$ be the permutation group, $P_\sigma f(x_1,\ldots,x_N)=f(x_{\sigma(1)},\ldots,x_{\sigma(N)})$, and $\mathcal A=(1/N!)\sum_{\sigma\in S_N}\operatorname{sgn}(\sigma)P_\sigma$. Applying this signed average to $f(x_1,\ldots,x_N)=\prod_i\varphi_i(x_i)$ gives $\Phi_\varphi/\sqrt{N!}$. The average is an orthogonal projection: inversion pairs each unitary permutation operator with its adjoint, and each permutation occurs $N!$ times in the double sum for $\mathcal A^2$.

For two ordered $N$-orbital lists $\varphi$ and $\chi$, their [overlap identity](overlap-of-two-slater-determinants.md) is $\langle\Phi_\varphi,\Phi_\chi\rangle=\det[\langle\varphi_i,\chi_j\rangle]$, with the inner product conjugate-linear in its first entry. In particular, for increasing $N$-element subsets $I,J$ of the same ordered orthonormal family, the overlap is $1$ if $I=J$ and $0$ otherwise. Thus the determinants used for distinct occupation states are orthogonal and each has norm one. For an arbitrary list the squared norm is its Gram determinant: orthonormality suffices but is not necessary for norm one, and a dependent list gives the zero vector.

If positions are measured in metres and the orbitals carry the usual probability-amplitude units, a one-electron orbital has units m$^{-3/2}$ and its $N$-electron determinant has units m$^{-3N/2}$. These units follow from a dimensionless integrated probability and a dimensionless spin count.

## Context

A Hartree–Fock reference uses one determinant; configuration interaction allows a linear combination of them. A general antisymmetric state need not be a single determinant. In the occupation-number convention of Cao et al. (§2.3), each bit in a basis label specifies whether its spin-orbital is occupied. The label corresponds to a determinant of the occupied orbitals, not to a separate electron for each qubit. Approximating a physical state by one determinant is a modeling choice, not a consequence of this definition.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with $p=2$ and complex values.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), applied to the finite orbital-value matrix.

## Proof depends on

- [Tonelli for products](../../../MeasureTheory/integration/products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md), applied to squared orbital magnitudes.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md), to factor inner products of occupation states.

## Expansion

Each term of the determinant is a product of one orbital in each coordinate. Its squared $L^2$ norm is the product of their squared norms by Tonelli, so the finite sum is in $L^2$. Replacing a representative off a null set changes the expression only on a finite union of null coordinate cylinders in the product measure. The permutation expansion gives the stated relation with $\mathcal A$.

For the occupation-state overlap, expand the two determinants in orbital products. Integration separates by coordinate, so a pair of terms contributes zero unless its orbital labels match in every coordinate. Distinct occupied sets cannot match. For the same increasingly ordered set, exactly $N!$ pairs match; each has sign product $+1$ and product of orbital norms squared equal to $1$. The two prefactors supply $1/N!$, giving unit overlap. This also proves the orthonormal occupation-state case directly, without assuming the general mixed-overlap theorem.

## Sources

- *Physical Chemistry* (Chemistry LibreTexts edition), [§8.6, “Determinantal Wavefunctions”](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Physical_Chemistry_(LibreTexts)/08%3A_Multielectron_Atoms/8.06%3A_Antisymmetric_Wavefunctions_can_be_Represented_by_Slater_Determinants), Eq. (8.6.4) and the general $N$-electron display following Eq. (8.6.5): the coordinate determinant with prefactor $1/\sqrt{N!}$, using electrons as rows. The overlap result linked above states the norm for arbitrary orbital lists.
- M. Lewin, E. H. Lieb and R. Seiringer, *Universal Functionals in Density Functional Theory*, in *Density Functional Theory* (Springer, 2023), [doi:10.1007/978-3-031-22340-2_3](https://doi.org/10.1007/978-3-031-22340-2_3), [§2.4, Eq. (19), arXiv:1912.10424v4](https://arxiv.org/abs/1912.10424v4). Their coordinate formula uses an orthonormal list; the definition above uses the same determinant for arbitrary square-integrable orbitals, without asserting that it is normalized.
- Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, *Chemical Reviews* **119** (2019), 10856–10915, [doi:10.1021/acs.chemrev.8b00803](https://doi.org/10.1021/acs.chemrev.8b00803). In [arXiv:1812.09976v2](https://arxiv.org/abs/1812.09976v2), §2.1 describes Hartree–Fock and configuration interaction; §2.3, p. 28, gives the occupation-basis correspondence. Appendix A describes spin-orbitals; Appendix B describes mappings to qubits.
