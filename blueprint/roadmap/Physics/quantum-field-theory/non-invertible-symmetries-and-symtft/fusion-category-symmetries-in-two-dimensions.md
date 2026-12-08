# Topological defect lines and fusion-category symmetries in 1+1D

A fusion-category symmetry of a 1+1D quantum system is a unitary fusion category $\mathcal{C}$ represented by topological defect line operators $\widehat{\mathcal{L}}_a$ commuting with the Hamiltonian and satisfying the fusion ring $\widehat{\mathcal{L}}_a \widehat{\mathcal{L}}_b = \sum_c N_{ab}^c \widehat{\mathcal{L}}_c$.

Let $\mathcal{C}$ be a unitary [fusion category](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{C})$, [fusion rules](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md) $N_{ab}^c$, [quantum dimensions](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md) $d_a \ge 1$, and unitary skeletal [$F$-symbols](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md). Let $(\mathcal{H}_{S^1}, H, |\Omega\rangle)$ be the Hilbert space, Hamiltonian, and unique normalized vacuum state of a 1+1D quantum field theory (or finite-volume lattice model on $S^1$).

A **$\mathcal{C}$-symmetry realization** consists of:

1. **Defect-line operators:** for each simple object $a \in \mathrm{Irr}(\mathcal{C})$, a bounded linear operator $\widehat{\mathcal{L}}_a \in \operatorname{End}(\mathcal{H}_{S^1})$ commuting with $H$ and realizing a $*$-representation of the fusion ring $K_0(\mathcal{C})$:

$$
[\widehat{\mathcal{L}}_a, H] = 0, \qquad \widehat{\mathcal{L}}_a \widehat{\mathcal{L}}_b = \sum_{c \in \mathrm{Irr}(\mathcal{C})} N_{ab}^c \, \widehat{\mathcal{L}}_c, \qquad \widehat{\mathcal{L}}_a^\dagger = \widehat{\mathcal{L}}_{a^*}, \qquad \widehat{\mathcal{L}}_{\mathbf{1}} = I,
$$

with vacuum expectation value $\langle \Omega | \widehat{\mathcal{L}}_a | \Omega \rangle = d_a \ge 1$;
2. **Defect-network and twisted-sector data:** for each $a \in \mathrm{Irr}(\mathcal{C})$, a defect Hilbert space $\mathcal{H}_a$ on $S^1$ with a spatial defect line $\mathcal{L}_a$ inserted, and topological point-junction spaces $V_{ab}^c = \operatorname{Hom}_{\mathcal{C}}(X_c, X_a \otimes X_b)$ whose recoupling on oriented surfaces is governed by the $F$-symbols of $\mathcal{C}$.

The invertible defect lines form the Picard group subcategory $\mathrm{Pic}(\mathcal{C}) = \{a \in \mathrm{Irr}(\mathcal{C}) : d_a = 1\}$, specializing to ordinary finite-group global symmetries when $\mathcal{C} = \mathrm{Vec}_G^\omega$.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](../fusion-and-modular-tensor-categories/fusion-ring-and-fusion-rules.md)
- [F-symbols and the skeletal pentagon equation](../fusion-and-modular-tensor-categories/f-symbols-and-pentagon-equation.md)
- [Quantum dimensions and global categorical dimension](../fusion-and-modular-tensor-categories/quantum-dimension-and-global-dimension.md)

## Sources

- [C.-M. Chang, Y.-H. Lin, S.-H. Shao, Y. Wang, X. Yin, *Topological defect lines and renormalization group flows in two dimensions*, JHEP 01 (2019), 026, Section 2](https://doi.org/10.1007/jhep01(2019)026)
- [L. Bhardwaj, Y. Tachikawa, *On finite symmetries and their gauging in two dimensions*, JHEP 03 (2018), 189, Section 2](https://doi.org/10.1007/jhep03(2018)189)
- [R. Thorngren, Y. Wang, *Fusion category symmetry. Part I. Anomaly in-flow and gapped phases*, JHEP 04 (2024), 132, Section 2](https://doi.org/10.1007/jhep04(2024)132)
