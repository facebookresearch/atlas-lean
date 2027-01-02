# The split relative Picard sequence

Let $f\colon X\to S$ be a morphism of schemes with a section $e$. For each $S$-scheme $T$, put $X_T=X\times_S T$ and denote the resulting morphism and section by $f_T\colon X_T\to T$ and $e_T\colon T\to X_T$. Assume that the canonical map

$$
\mathcal O_T\longrightarrow (f_T)_*\mathcal O_{X_T}
$$

is an isomorphism for **every** such $T$.

Write $\operatorname{Pic}(Y)$ for the group of isomorphism classes of line bundles on a scheme $Y$ under tensor product. Let $\mathrm{Pic}_{X/S}$ be the fppf sheafification of $T\mapsto\operatorname{Pic}(X_T)$, with pullback as restriction. Let $q_T$ be the map to the sheafification.

For each $T$ the sequence of abelian groups

$$
0\longrightarrow\operatorname{Pic}(T)\xrightarrow{f_T^*}
\operatorname{Pic}(X_T)\xrightarrow{q_T}\mathrm{Pic}_{X/S}(T)\longrightarrow 0
$$

is split exact. The retraction of $f_T^*$ is $e_T^*$. In particular, $q_T$ identifies $\ker(e_T^*)$ with $\mathrm{Pic}_{X/S}(T)$.

## Remarks

The source's claims beyond the statement above.

For fixed $T\to S$, forgetting the rigidification identifies the isomorphism classes of line bundles rigidified along $e_T$ with that same kernel. An automorphism preserving the rigidification is the identity (Stacks Project, Tag 0D24, as rendered on 2026-12-20 (copy accessed 15:41 UTC), Lemma 99.11.7 and its proof).

## Depends on

- [Line bundles rigidified along a section](line-bundles-rigidified-along-a-section.md), for the section, the pullbacks and the rigidified description of the kernel
- [Module Tensor](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/line-bundles/line-bundle-tensor/module-tensor.md), for the tensor product of line bundles
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [The topology induced on an over category](../../../CategoryTheory/sites-and-sheaves/functors-of-sites-and-pullback/topology-on-an-over-category.md)
- `AlgebraicGeometry.Scheme.Modules.pushforward` for direct image and `CategoryTheory.presheafToSheaf` for sheafification

## Proof depends on

- [Endomorphisms of invertible sheaves are global functions](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/endomorphisms-of-invertible-sheaves-are-base-sca/exists-unique-app-eq-smul.md)
- [Flat morphisms locally of finite presentation are universally open](../../schemes-and-morphisms/flat-morphisms-and-descent/universal-openness-of-flat-morphisms-locally-of-finite-presentation.md)
- [Quasi-compactness of a family](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/quasi-compact-covering-families-of-schemes/quasi-compactness-of-a-family.md)
- [Descent datum for quasi-coherent sheaves](../../algebraic-stacks/flat-descent/descent-datum-for-quasi-coherent-sheaves.md)
- [Fpqc descent for quasi-coherent sheaves](../../algebraic-stacks/flat-descent/fpqc-descent-for-quasi-coherent-sheaves.md)
- [Fpqc descent of finiteness and flatness of quasi-coherent sheaves](../../algebraic-stacks/flat-descent/fpqc-descent-of-quasi-coherent-module-properties.md)

## Sources

- [Stacks Project, Tag 0D24, as rendered on 2026-12-20 (copy accessed 15:41 UTC)](https://stacks.math.columbia.edu/tag/0D24), §99.11, opening conventions and Situation 99.11.1, Lemmas 99.11.3–4 and their proofs, and Lemma 99.11.7 with its proof. Here the spaces are schemes and the map $T\to S$ is fixed when taking isomorphism classes.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [direct image of modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Modules/Sheaf.lean#L165) and [sheafification](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheafification.lean#L73), for the two functors.
