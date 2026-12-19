# Overlap of two Slater determinants

The overlap of two Slater determinants of the same electron number is the determinant of the matrix of one-electron overlaps. The two orbital lists need not be orthonormal, and the matrix need not be invertible.

Let $N\geq1$ and let $\varphi_1,\ldots,\varphi_N$ and $\chi_1,\ldots,\chi_N$ be two ordered lists in the complex one-electron $L^2$ space of position and spin. Let $\Phi_\varphi,\Phi_\chi$ be their [Slater determinants](slater-determinant.md), each with the factor $1/\sqrt{N!}$. Take inner products conjugate-linear in the first entry, and set $S_{ij}=\langle\varphi_i,\chi_j\rangle$. Then

$$
\langle\Phi_\varphi,\Phi_\chi\rangle=\det S.
$$

This is an exact identity, not an estimate of a measured or fitted quantity.

## Remarks

**Occupation states.** Fix an ordered orthonormal family $(e_k)$ and two increasing lists of occupied modes $I=(i_1<\cdots<i_N)$ and $J=(j_1<\cdots<j_N)$. Write $\Phi_I$ and $\Phi_J$ for the determinants in those orders. The overlap matrix has entries $S_{ab}=\langle e_{i_a},e_{j_b}\rangle=\delta_{i_a j_b}$. It is the identity if $I=J$ and has a zero row otherwise. Thus the displayed overlap identity gives $\langle\Phi_I,\Phi_J\rangle=1$ for the same occupation list and $0$ for distinct lists. Increasing order fixes the signs of the occupation states.

With $\chi_i=\varphi_i$, the overlap matrix becomes the Gram matrix $G$. Thus $\|\Phi_\varphi\|^2=\det G$, so the determinant state is a unit vector exactly when $\det G=1$. It is zero exactly when the orbitals are linearly dependent; see also the [complex tensor-product version of the exclusion principle](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/antisymmetrized-products-and-the-exclusion-principle.md). For orthonormal $e_1,e_2$, the non-unit orbitals $2e_1,e_2/2$ give $G=\operatorname{diag}(4,1/4)$ and norm one. For $N=1$, the orbital $2e_1$ instead gives norm two. These examples are evaluations of the identity, not additional normalization assumptions.

For real finite-dimensional inner-product spaces the exterior-power identities cited below are formal counterparts: the mixed-product matrix there has entry $\langle x_j,y_i\rangle$, the transpose of the matrix used here. Transposition preserves the determinant. Taking identical lists gives the Gram determinant for the squared norm. These real finite-dimensional statements are not a proof of the complex $L^2$ identity.

## Depends on

- [Slater determinant](slater-determinant.md), including the measure and prefactor conventions.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant of $S$.

## Proof depends on

- [Hölder’s inequality for nonnegative functions](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with exponents $2,2$ for the two orbital magnitudes.
- [Tonelli for products](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/lintegral-fintype-prod-eq-prod.md), to establish absolute integrability in all $N$ coordinates.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md), iterated to factor each complex integral.

## Expansion

Expand the two determinants into permutations $\sigma,\tau$ assigning an orbital to each coordinate. For any indices $i,j$, Hölder’s inequality with exponents $2,2$ shows that $|\varphi_i|\,|\chi_j|$ is integrable. Tonelli applied to their product over separate coordinates gives absolute integrability of each term. Iterating Fubini then gives the product of its one-electron overlaps $S_{ij}$. The overlap is

$$
\frac{1}{N!}\sum_{\sigma,\tau\in S_N}
 \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)
 \prod_{j=1}^N S_{\sigma(j),\tau(j)}.
$$

For each relative permutation $\pi=\tau\sigma^{-1}$ the product is $\prod_i S_{i,\pi(i)}$ and the sign is $\operatorname{sgn}(\pi)$. There are $N!$ such pairs for each $\pi$; cancellation of the prefactor leaves the Leibniz formula for $\det S$. No division by $\det S$ occurs.

## Sources

- J. Rodríguez-Laguna, L. M. Robledo and J. Dukelsky, *Efficient computation of matrix elements of generic Slater determinants*, *Physical Review A* **101** (2020), 012105, [doi:10.1103/PhysRevA.101.012105](https://doi.org/10.1103/PhysRevA.101.012105). In [arXiv:1909.12634v1](https://arxiv.org/abs/1909.12634v1), §II, Eqs. (1)–(12), the authors form two determinants with arbitrary creation operators and prove $\langle A|B\rangle=\det S$ for $S_{ij}=\langle a_i|b_j\rangle$. The finite set of orbitals in the two lists spans a finite-dimensional one-electron subspace. The Expansion gives the coordinate calculation with the same prefactor and inner-product convention.
- Real finite-dimensional counterparts: Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`exteriorPower.inner_ιMulti_ιMulti` and `exteriorPower.inner_ιMulti_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/ExteriorPower.lean#L126-L132).
