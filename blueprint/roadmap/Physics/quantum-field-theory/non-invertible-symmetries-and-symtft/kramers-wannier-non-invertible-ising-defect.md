# Kramers–Wannier duality as a non-invertible Ising defect on the spin chain

On a periodic $L$-site transverse-field Ising spin chain at the self-dual point $h = 1$, the lattice Kramers–Wannier operator $\mathsf{D}$ commutes with the Hamiltonian, satisfies $\eta \mathsf{D} = \mathsf{D} \eta = \mathsf{D}$ and $\mathsf{D}^2 = (1 + \eta) T$, and has a $2^{L-1}$-dimensional kernel, realizing the non-invertible Ising duality defect.

Let $L \ge 2$ and consider the tensor-product Hilbert space $\mathcal{H} = (\mathbb{C}^2)^{\otimes L}$ with computational $Z$-basis $\{|s_1, \dots, s_L\rangle : s_j \in \{0, 1\}\}$ ($Z_j |s\rangle = (-1)^{s_j} |s\rangle$, $X_j$ flipping bit $j$, periodic indexing $j + L \equiv j$). The **transverse-field Ising chain Hamiltonian** at coupling $h \in \mathbb{R}$ is

$$
H_{\mathrm{TFIM}}(h) = -\sum_{j=1}^L \bigl(Z_j Z_{j+1} + h X_j\bigr),
$$

with global $\mathbb{Z}/2$ spin-flip symmetry $\eta = \prod_{j=1}^L X_j$ ($\eta^2 = I$) and unitary one-site lattice translation $T$ ($T O_j T^{-1} = O_{j+1}$). Define the **lattice Kramers–Wannier operator** $\mathsf{D} \in \operatorname{End}(\mathcal{H})$ in the $Z$-basis by

$$
\langle t_1, \dots, t_L | \mathsf{D} | s_1, \dots, s_L \rangle = \frac{1}{2^{L/2}} (-1)^{\sum_{j=1}^L s_j (t_j + t_{j+1})}.
$$

**Theorem (Lattice Ising non-invertible symmetry algebra).**

1. **Duality intertwining and exact symmetry at criticality:** For every site $j \in \{1, \dots, L\}$,

$$
\mathsf{D} \, Z_j Z_{j+1} = X_{j+1} \, \mathsf{D}, \qquad \mathsf{D} \, X_j = Z_j Z_{j+1} \, \mathsf{D}.
$$

Hence $\mathsf{D} H_{\mathrm{TFIM}}(h) = h \, H_{\mathrm{TFIM}}(1/h) \mathsf{D}$ for $h \ne 0$, and at the self-dual point $h = 1$, $[\mathsf{D}, H_{\mathrm{TFIM}}(1)] = 0$.
2. **Non-invertible fusion algebra with lattice translation:** The operators $I, \eta, \mathsf{D}$ obey

$$
\eta^2 = I, \qquad \eta \mathsf{D} = \mathsf{D} \eta = \mathsf{D}, \qquad \mathsf{D}^2 = (I + \eta) T, \qquad \mathsf{D}^\dagger \mathsf{D} = \mathsf{D} \mathsf{D}^\dagger = I + \eta,
$$

which realizes the [Ising fusion rules](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md) ($\psi \otimes \psi = 1$, $\psi \otimes \sigma = \sigma$, $\sigma \otimes \sigma = 1 \oplus \psi$) on the lattice up to the translation operator $T$ (and exact Ising fusion in the continuum zero-momentum limit).
3. **Non-invertibility:** The kernel $\ker(\mathsf{D}) = \{|\psi\rangle \in \mathcal{H} : \eta |\psi\rangle = -|\psi\rangle\}$ has dimension $2^{L-1} \ge 2$, so $\mathsf{D}$ is not invertible, providing an explicit microscopic witness of a [non-unitary non-invertible symmetry operator](non-invertible-symmetry-quantum-dimension-criterion.md).

## Depends on

- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Non-unitarity and operator-norm bound for non-invertible symmetry lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Proof depends on

- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Non-unitarity and operator-norm bound for non-invertible symmetry lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Informally uses

- [Kramers–Wannier duality](../../../StatisticalMechanics/exact-solutions/kramers-wannier-duality/ising-z-self-dual-of-edge-crossing.md)

## Sources

- [N. Seiberg, S. Seifnashri, S.-H. Shao, *Non-invertible symmetries and LSM-type constraints on a tensor product Hilbert space*, SciPost Phys. 16 (2024), 154, Section 2](https://doi.org/10.21468/scipostphys.16.6.154)
- [D. Aasen, R. S. K. Mong, P. Fendley, *Topological defects on the lattice: I. The Ising model*, J. Phys. A 49 (2016), 354001, Sections 2 and 3](https://doi.org/10.1088/1751-8113/49/35/354001)
