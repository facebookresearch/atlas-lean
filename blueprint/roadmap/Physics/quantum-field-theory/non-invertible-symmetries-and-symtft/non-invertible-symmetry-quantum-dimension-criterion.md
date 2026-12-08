# Non-unitarity and operator-norm bound for non-invertible symmetry lines

For a unitary fusion-category symmetry represented by defect-line operators $\widehat{\mathcal{L}}_a$ on a Hilbert space $\mathcal{H}_{S^1}$, every eigenvalue of $\widehat{\mathcal{L}}_a$ satisfies $|\lambda| \le d_a$, and $\widehat{\mathcal{L}}_a$ is unitary if and only if $d_a = 1$ (equivalently $a \otimes x$ is simple for every simple $x$).

Let $\mathcal{C}$ be a unitary (hence pseudo-unitary) [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a = \operatorname{FPdim}(X_a) \ge 1$, realized as a [1+1D fusion-category symmetry](fusion-category-symmetries-in-two-dimensions.md) by bounded linear operators $\{\widehat{\mathcal{L}}_a : a \in \mathrm{Irr}(\mathcal{C})\}$ on a Hilbert space $\mathcal{H}_{S^1}$ with unique vacuum $|\Omega\rangle$ satisfying $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle = d_a$.

**Theorem (Spectral bound and non-unitarity of non-invertible symmetry operators).** For any simple object $a \in \mathrm{Irr}(\mathcal{C})$:

1. **Operator-norm and spectral bound:** Because $\{\widehat{\mathcal{L}}_x\}$ is a $*$-representation of the finite-dimensional $C^*$-algebra $K_0(\mathcal{C}) \otimes \mathbb{C}$ with $\widehat{\mathcal{L}}_a |\Omega\rangle = d_a |\Omega\rangle$, the operator norm and spectral radius of $\widehat{\mathcal{L}}_a$ equal $d_a$:

$$
\|\widehat{\mathcal{L}}_a\| = d_a, \qquad |\lambda| \le d_a \quad \text{for every eigenvalue } \lambda \text{ of } \widehat{\mathcal{L}}_a.
$$

2. **Unitarity criterion:** The following are equivalent:
   - $\widehat{\mathcal{L}}_a$ is a unitary operator ($\widehat{\mathcal{L}}_a^\dagger \widehat{\mathcal{L}}_a = I$);
   - $a$ is invertible in $\mathcal{C}$, which by the [Frobenius–Perron dimension characterization](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md) holds if and only if $d_a = 1$;
   - $a \otimes x$ is simple for every $x \in \mathrm{Irr}(\mathcal{C})$.
3. **Failure of unitarity when $d_a > 1$:** Whenever $d_a > 1$ (as for the [Ising](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md) duality line $\sigma$ with $d_\sigma = \sqrt{2}$),

$$
\widehat{\mathcal{L}}_a^\dagger \widehat{\mathcal{L}}_a = I + \sum_{c \ne \mathbf{1}} N_{a^* a}^c \, \widehat{\mathcal{L}}_c \ne I
$$

satisfies $\langle \Omega | \widehat{\mathcal{L}}_a^\dagger \widehat{\mathcal{L}}_a | \Omega \rangle = d_a^2 > 1$, so $\widehat{\mathcal{L}}_a$ is non-unitary and cannot represent a group element.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Frobenius–Perron dimension of a fusion category](../fusion-and-modular-tensor-categories/frobenius-perron-dimension.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)
- [Ising fusion ring, quantum dimensions, and non-invertibility](../fusion-and-modular-tensor-categories/ising-fusion-category-and-quantum-dimensions.md)
- [Topological defect lines and fusion-category symmetries in 1+1D](fusion-category-symmetries-in-two-dimensions.md)

## Sources

- [C.-M. Chang, Y.-H. Lin, S.-H. Shao, Y. Wang, X. Yin, *Topological defect lines and renormalization group flows in two dimensions*, JHEP 01 (2019), 026, Section 2.2](https://doi.org/10.1007/jhep01(2019)026)
- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Proposition 3.3.9 and Section 4.10](https://doi.org/10.1090/surv/205)
