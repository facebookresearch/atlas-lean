# Coriolis Zeta Sum Rules

The Coriolis coupling matrices of a molecule are orthogonal transforms of the axial rotation generators, which forces exact sum rules: each mode's squared couplings sum to at most one per axis and to exactly two over all axes and all coordinates.

Let a molecule have $N$ nuclei and let $L$ be a real orthogonal $3N \times 3N$ matrix whose columns $l_k = (l_{i,k\beta})$, $k = 1, \dots, 3N$, are the mass-weighted Cartesian displacement patterns of all normal coordinates (vibrational coordinates together with the external translations and rotations). For each axis $\alpha \in \{x,y,z\}$ let $A_\alpha$ be the $3 \times 3$ matrix $(A_\alpha)_{\beta\gamma} = \varepsilon_{\alpha\beta\gamma}$, and define the Coriolis matrix

$$
\zeta^\alpha = L^{\mathsf T} (I_N \otimes A_\alpha) L , \qquad \zeta^\alpha_{kl} = \sum_{i=1}^{N} \sum_{\beta\gamma} \varepsilon_{\alpha\beta\gamma} \, l_{i,k\beta} \, l_{i,l\gamma} .
$$

Then each $\zeta^\alpha$ is antisymmetric, and for every coordinate $k$ and axis $\alpha$,

$$
\sum_{l=1}^{3N} (\zeta^\alpha_{kl})^2 = 1 - \sum_{i=1}^{N} l_{i,k\alpha}^2 \le 1, \qquad \sum_{\alpha} \sum_{l=1}^{3N} (\zeta^\alpha_{kl})^2 = 2 .
$$

Restricting $l$ to the $3N-6$ (or $3N-5$) vibrational coordinates gives $\sum_{\alpha}\sum_{l \,\mathrm{vib}} (\zeta^\alpha_{kl})^2 \le 2$. Moreover, if the vibrational columns of $L$ are changed by any orthogonal transformation within each symmetry species (for instance by changing the force field while keeping masses and geometry), then for species $\Gamma, \Gamma'$ the block sums $\sum_{k \in \Gamma} \sum_{l \in \Gamma'} (\zeta^\alpha_{kl})^2$ are unchanged; they depend only on masses and equilibrium geometry.

## Context

Zeta constants govern first-order Coriolis splittings of degenerate vibrations and rotational constant corrections; sum rules of Meal-Polo type fix combinations of them from geometry alone. They are used to assign degenerate bands and constrain force fields.

## Depends on

None.

## Proof depends on

None.

## Expansion

Antisymmetry follows from $A_\alpha^{\mathsf T} = -A_\alpha$. Since $L$ is orthogonal, $\sum_l (\zeta^\alpha_{kl})^2 = (\zeta^\alpha \zeta^{\alpha\mathsf T})_{kk} = (L^{\mathsf T}(I_N \otimes A_\alpha A_\alpha^{\mathsf T})L)_{kk}$, and $A_\alpha A_\alpha^{\mathsf T}$ is the orthogonal projector onto the plane perpendicular to axis $\alpha$; summing the three projectors gives $2I_3$ and normalization $\lVert l_k \rVert = 1$ gives the value $2$. The block invariance holds because the Frobenius norm of $P_\Gamma (I_N \otimes A_\alpha) P_{\Gamma'}$, with $P_\Gamma$ the orthogonal projector onto the mass-weighted vibrational subspace of species $\Gamma$, is invariant under orthogonal changes of basis inside each subspace, and these subspaces are fixed by masses and geometry. Prerequisites: Kronecker-product identities, mass-weighted symmetry subspaces orthogonal to the external motions, and orthogonal invariance of the Frobenius norm.

## Sources

- J. H. Meal, S. R. Polo, Vibration-Rotation Interaction in Polyatomic Molecules. I. The Zeta Matrices, J. Chem. Phys. 24, 1119-1125 (1956), [doi:10.1063/1.1742728](https://doi.org/10.1063/1.1742728)
- J. H. Meal, S. R. Polo, Vibration-Rotation Interaction in Polyatomic Molecules. II. The Determination of Coriolis Coupling Coefficients, J. Chem. Phys. 24, 1126-1133 (1956), [doi:10.1063/1.1742729](https://doi.org/10.1063/1.1742729)
