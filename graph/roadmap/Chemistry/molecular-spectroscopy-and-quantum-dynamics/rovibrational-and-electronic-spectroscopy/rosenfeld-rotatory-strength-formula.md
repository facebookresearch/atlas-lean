# Rosenfeld Optical Rotatory Strength Theorem

Optical activity of an isotropic sample is governed by rotatory strengths, the imaginary parts of products of electric- and magnetic-dipole transition moments; these vanish for molecules with an improper rotation symmetry and change sign between enantiomers.

Let $H$ be a spin-free molecular Hamiltonian with nondegenerate ground state $|0\rangle$ of energy $E_0$, let $\boldsymbol\mu$ be the electric dipole operator and $\mathbf m = -\frac{e}{2m_ec}\sum_j \mathbf r_j \times \mathbf p_j$ the orbital magnetic dipole operator (Gaussian units). For an energy level $E_n > E_0$ with spectral projector $P_n$, define the rotatory strength

$$
R_{0n} = \operatorname{Im}\langle 0|\boldsymbol\mu \cdot P_n \mathbf m|0\rangle = \operatorname{Im}\sum_i \langle 0|\boldsymbol\mu|n_i\rangle \cdot \langle n_i|\mathbf m|0\rangle,
$$

with $\{|n_i\rangle\}$ any orthonormal basis of the level. If $|0\rangle$ and the $|n_i\rangle$ can be chosen real, then $\langle 0|\boldsymbol\mu|n_i\rangle \cdot \langle n_i|\mathbf m|0\rangle$ is purely imaginary. If $H$ commutes with a unitary $U$ implementing an improper orthogonal transformation $O$ ($\det O = -1$) of all particle coordinates, so that $U\boldsymbol\mu U^{-1} = O^{\mathsf T}\boldsymbol\mu$ and $U\mathbf m U^{-1} = -O^{\mathsf T}\mathbf m$, then $R_{0n} = 0$ for every $n$. If $H^\ast = UHU^{-1}$ is the mirror-image (enantiomeric) Hamiltonian, then its rotatory strengths are $R^\ast_{0n} = -R_{0n}$. In Rosenfeld's theory the optical rotation of a dilute isotropic sample at frequency $\nu$ away from absorption is proportional to $N\nu^2\beta(\nu)$, where $N$ is the number density and

$$
\beta(\nu) = \frac{c}{3\pi h}\sum_n \frac{R_{0n}}{\nu_{n0}^2 - \nu^2}, \qquad \nu_{n0} = \frac{E_n - E_0}{h} .
$$

## Context

The rotatory strength is the fundamental molecular quantity of chiroptical spectroscopy: it determines circular dichroism band areas and optical rotatory dispersion. Its symmetry properties encode why only chiral molecules are optically active.

## Depends on

None.

## Proof depends on

None.

## Expansion

For real states, $\boldsymbol\mu$ is a real multiplication operator while $\mathbf m$ contains $\mathbf p = -i\hbar\nabla$, so its matrix elements between real functions are purely imaginary. For the symmetry statement, $P_n$ commutes with $U$ and $U|0\rangle = e^{i\theta}|0\rangle$, so $\langle 0|\boldsymbol\mu\cdot P_n\mathbf m|0\rangle = \langle 0|U\boldsymbol\mu U^{-1}\cdot P_n U\mathbf m U^{-1}|0\rangle = -\langle 0|\boldsymbol\mu\cdot P_n\mathbf m|0\rangle$ by orthogonality of $O$; the enantiomer statement is the same computation with $U$ mapping eigenstates of $H$ to those of $H^\ast$. The dispersion formula follows from time-dependent perturbation theory for the induced magnetic-dipole-electric-dipole response, averaged over orientations. Prerequisites: transformation of polar and axial vector operators under improper rotations, spectral projectors of degenerate levels, linear-response theory for the mixed electric-magnetic polarizability, and isotropic averaging of pseudoscalars.

## Sources

- L. Rosenfeld, Quantenmechanische Theorie der naturlichen optischen Aktivitat von Flussigkeiten und Gasen, Z. Phys. 52, 161-174 (1929), [doi:10.1007/BF01342393](https://doi.org/10.1007/BF01342393)
- E. U. Condon, Theories of Optical Rotatory Power, Rev. Mod. Phys. 9, 432-457 (1937), [doi:10.1103/RevModPhys.9.432](https://doi.org/10.1103/RevModPhys.9.432)
