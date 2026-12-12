# Wang Block Factorization of the Asymmetric-Top Hamiltonian

In the symmetric-top basis the rigid asymmetric-top Hamiltonian couples only projections differing by zero or two, and in Wang's symmetrized basis each rotational energy matrix splits into four independent blocks labeled by even or odd projection and by the sign of the combination.

Let $X, Y, Z > 0$ be rotational constants (energy units) about principal axes $x, y, z$, and let $J_x, J_y, J_z$ be dimensionless molecule-fixed angular momentum components with $J_\pm = J_x \pm iJ_y$ in the convention where the molecule-fixed matrix elements are real. Fix an integer $J \ge 0$ and let $\{|J, K\rangle : K = -J, \dots, J\}$ be the symmetric-top basis (for a fixed laboratory projection $M$) with $J_z|J,K\rangle = K|J,K\rangle$. The rigid-rotor Hamiltonian

$$
H = XJ_x^2 + YJ_y^2 + ZJ_z^2 = \tfrac12(X+Y)\mathbf{J}^2 + \left(Z - \tfrac12(X+Y)\right)J_z^2 + \tfrac14(X - Y)\left(J_+^2 + J_-^2\right)
$$

has $\langle J,K'|H|J,K\rangle = 0$ unless $K' - K \in \{0, \pm 2\}$, and its matrix is invariant under the relabeling $K \mapsto -K$. Define the Wang functions $|J,0,+\rangle = |J,0\rangle$ and, for $K \ge 1$,

$$
|J,K,\pm\rangle = \frac{1}{\sqrt2}\left(|J,K\rangle \pm |J,-K\rangle\right).
$$

In this orthonormal basis the $(2J+1)$-dimensional matrix of $H$ is block diagonal with four blocks: $E^+$ (even $K$, sign $+$, including $K=0$), $E^-$ (even $K \ge 2$, sign $-$), $O^+$ (odd $K$, sign $+$) and $O^-$ (odd $K$, sign $-$). For even $J$ their dimensions are $J/2+1$, $J/2$, $J/2$, $J/2$; for odd $J$ they are $(J+1)/2$, $(J-1)/2$, $(J+1)/2$, $(J+1)/2$. The blocks are the joint eigenspaces of the commuting involutions $(-1)^{J_z}$ (the rotation by $\pi$ about $z$) and $K \mapsto -K$, the latter agreeing up to a $J$-dependent sign fixed by phase conventions with the rotation by $\pi$ about $x$, so they correspond to the irreducible representations of the four-group $D_2$.

## Context

Wang's factorization reduces the rigid asymmetric-rotor problem to four smaller matrices for each $J$ and gives the $D_2$ symmetry labels used in assigning asymmetric-top spectra and nuclear-spin statistics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $J_z^2$ and $\mathbf J^2$ are diagonal and $J_\pm^2$ shifts $K$ by $\pm 2$, only $\Delta K \in \{0, \pm 2\}$ survive, which also separates even from odd $K$. The matrix element $\langle J,K+2|J_+^2|J,K\rangle = \sqrt{(J-K)(J-K-1)(J+K+1)(J+K+2)}$ equals $\langle J,-K-2|J_-^2|J,-K\rangle$, so the reflection $P: |J,K\rangle \mapsto |J,-K\rangle$ commutes with $H$ and the $\pm 1$ eigenspaces of $P$ restricted to even and odd $K$ are invariant. Counting basis vectors in each class gives the dimensions. Prerequisites: angular momentum ladder matrix elements in the molecule-fixed convention, simultaneous diagonalization of commuting involutions, and the character table of $D_2$.

## Sources

- S. C. Wang, On the Asymmetrical Top in Quantum Mechanics, Phys. Rev. 34, 243-252 (1929), [doi:10.1103/PhysRev.34.243](https://doi.org/10.1103/PhysRev.34.243)
