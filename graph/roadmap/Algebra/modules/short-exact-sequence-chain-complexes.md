# Short exact sequence of chain complexes of $R$-modules

Let $R$ be a ring with identity. Let $A_\bullet,B_\bullet,C_\bullet$ be chain complexes of left $R$-modules indexed by the integers, with differentials lowering degree by one. For chain maps $i$ and $j$, the sequence

$$
0\longrightarrow A_\bullet\xrightarrow{i} B_\bullet\xrightarrow{j} C_\bullet\longrightarrow 0
$$

is **short exact** if in every degree $n\in\mathbb Z$ the sequence of module homomorphisms

$$
0\longrightarrow A_n\xrightarrow{i_n}B_n\xrightarrow{j_n}C_n\longrightarrow 0
$$

is exact. This means that $i_n$ is injective, $\operatorname{im}i_n=\ker j_n$ in $B_n$, and $j_n$ is surjective. The case $R=\mathbb Z$ is the convention for chain complexes of abelian groups.

## Depends on

- [Ring with identity](../rings-and-fields/ring-with-identity.md)
- [Module over a semiring](module.md) for the terms in each degree.
- [Linear map](linear-map.md) for the differentials and components.
- [Chain maps and morphisms of homological complexes](../../CategoryTheory/homological-algebra/complexes-and-homology/chain-maps-of-homological-complexes.md) for the complexes, their indexing and the equations for $i$ and $j$.
- [Exact pair of maps and exact sequences of groups](exact-sequence-groups.md) for the additive test at each interior term of the sequence.
- [Exactness of two consecutive linear maps](exactness-of-two-linear-maps.md) for the image and kernel at the middle term.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`ShortComplex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Basic.lean#L33-L45 "ShortComplex") and [`ShortComplex.ShortExact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/ShortExact.lean#L33-L36 "ShortComplex.ShortExact") for categorical short exactness, and [`HomologicalComplex.shortExact_iff_degreewise_shortExact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplexAbelian.lean#L68-L75 "HomologicalComplex.shortExact_iff_degreewise_shortExact") for the test in each degree via [`HomologicalComplex.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L337-L339 "HomologicalComplex.eval").
- At the same revision, [`ShortComplex.moduleCat_exact_iff_range_eq_ker`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean#L54-L57 "ShortComplex.moduleCat_exact_iff_range_eq_ker"), [`ModuleCat.mono_iff_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/EpiMono.lean#L46-L47 "ModuleCat.mono_iff_injective") and [`ModuleCat.epi_iff_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/EpiMono.lean#L53-L54 "ModuleCat.epi_iff_surjective") give the three module conditions. For abelian groups see [`AddCommGroup.uniqueIntModule`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/NatInt.lean#L186-L188 "AddCommGroup.uniqueIntModule") and [`AddMonoidHom.toIntLinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/LinearMap/Defs.lean#L709-L712 "AddMonoidHom.toIntLinearMap").
- Peter J. Hilton and Urs Stammbach, [*A Course in Homological Algebra*](https://doi.org/10.1007/978-1-4419-8566-8), 2nd edition, Graduate Texts in Mathematics, vol. 4, Springer-Verlag, 1997 (not read; unverified).
