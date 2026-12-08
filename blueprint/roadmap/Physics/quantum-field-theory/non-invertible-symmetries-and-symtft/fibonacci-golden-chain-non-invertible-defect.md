# Fibonacci golden chain and non-invertible Fibonacci symmetry defect

The periodic $L$-site Fibonacci golden chain realizes the rank-$2$ Fibonacci fusion category $\mathrm{Fib}$ on a constrained Hilbert space of Lucas dimension $L_L = \varphi^L + (-\varphi)^{-L}$, with an exact topological defect operator $Y_\tau$ obeying $Y_\tau^2 = 1 + Y_\tau$.

Let $\mathrm{Fib}$ be the unitary [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) of [rank](../../../CategoryTheory/monoidal-categories/fusion-categories/rank-of-a-fusion-category.md) $2$ over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathrm{Fib}) = \{1, \tau\}$ (both self-dual), nontrivial [fusion rule](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md) $\tau \otimes \tau \cong 1 \oplus \tau$, golden-ratio [quantum dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_\tau = \varphi = (1 + \sqrt{5})/2$ (solving $d_\tau^2 = 1 + d_\tau$), total quantum dimension $\mathcal{D} = \sqrt{1 + \varphi^2} = \sqrt{2 + \varphi}$, and unique nontrivial unitary [$F$-matrix](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md) in the basis $(1, \tau)$:

$$
[F^{\tau\tau\tau}_\tau] = \begin{pmatrix} \varphi^{-1} & \varphi^{-1/2} \\ \varphi^{-1/2} & -\varphi^{-1} \end{pmatrix}.
$$

For $L \ge 2$, the periodic **golden chain** is the [anyonic chain](fusion-category-symmetries-on-spin-chains.md) $\mathcal{H}_L(\mathrm{Fib}, \tau)$ spanned by periodic sequences $(x_1, \dots, x_L) \in \{1, \tau\}^L$ ($x_{L+1} = x_1$) with no two adjacent $1$'s, equipped with local Hamiltonian $H_{\mathrm{gold}} = -\sum_{j=1}^L P^{(1)}_{j-1, j, j+1}$, where $P^{(1)}_{j-1,j,j+1}$ projects the fusion of the two $\tau$-anyons adjacent to $x_j$ onto the trivial channel $1$ using $[F^{\tau\tau\tau}_\tau]$.

**Theorem (Fibonacci golden-chain dimension and non-invertible symmetry).**

1. **Lucas Hilbert-space dimension:** The dimension of $\mathcal{H}_L(\mathrm{Fib}, \tau)$ equals the $L$-th Lucas number

$$
\dim_{\mathbb{C}} \mathcal{H}_L(\mathrm{Fib}, \tau) = \operatorname{Tr}\!\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}^L = \varphi^L + (-\varphi)^{-L}.
$$

2. **Exact Fibonacci symmetry:** The topological defect operator $Y_\tau \in \operatorname{End}(\mathcal{H}_L(\mathrm{Fib}, \tau))$ constructed by fusing a $\tau$-loop around the ring via $[F^{\tau\tau\tau}_\tau]$ is Hermitian, commutes with every local projector ($[Y_\tau, P^{(1)}_{j-1,j,j+1}] = 0$ and $[Y_\tau, H_{\mathrm{gold}}] = 0$), and satisfies the exact Fibonacci fusion relation

$$
Y_\tau^2 = I + Y_\tau,
$$

with eigenvalues $\varphi = (1+\sqrt{5})/2$ and $-\varphi^{-1} = (1-\sqrt{5})/2$.
3. **Purely non-invertible symmetry:** Because $d_\tau = \varphi > 1$ and $\mathrm{Pic}(\mathrm{Fib}) = \{1\}$, $Y_\tau$ generates a [non-unitary non-invertible symmetry](non-invertible-symmetry-quantum-dimension-criterion.md) with no nontrivial invertible symmetry subgroup.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Non-unitarity and operator-norm bound for non-invertible symmetry lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Rank of a fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/rank-of-a-fusion-category.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Non-unitarity and operator-norm bound for non-invertible symmetry lines](non-invertible-symmetry-quantum-dimension-criterion.md)
- [Anyonic spin chains and matrix product operator symmetry algebras](fusion-category-symmetries-on-spin-chains.md)

## Sources

- [A. Feiguin, S. Trebst, A. W. W. Ludwig, M. Troyer, A. Kitaev, Z. Wang, M. H. Freedman, *Interacting anyons in topological quantum liquids: The golden chain*, Phys. Rev. Lett. 98 (2007), 160409, Equations (1)–(6)](https://doi.org/10.1103/physrevlett.98.160409)
- [M. Buican, A. Gromov, *Anyonic chains, topological defects, and conformal field theory*, Commun. Math. Phys. 356 (2017), 1017–1056, Section 3](https://doi.org/10.1007/s00220-017-2995-6)
