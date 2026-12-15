# Surjectivity testing on finitely presented affine schemes

Let $S$ be a scheme, let $F : (\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \mathrm{Set}$ be a limit-preserving functor on the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site, and let $U$ be an $S$-scheme. Limit preservation means that for every directed inverse system of affine $S$-schemes with limit $T = \varprojlim_i T_i$, the canonical map $\varinjlim_i F(T_i) \to F(T)$ is bijective. Let $f : U \to F$ be a smooth morphism representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md).

**Lemma.** Assume that for every affine $S$-scheme $V$ locally of finite presentation over $S$ and every $y \in F(V)$, the morphism of algebraic spaces

$$
U \times_{F,y} V \longrightarrow V
$$

is surjective. Then $f$ is surjective.

## Expansion

- Define smoothness of a transformation from a scheme to a functor that is representable by algebraic spaces (Algebraic Stacks, Definition 03YK, with Morphisms of Spaces, Definition 03ZC).
- Prove the affine inverse-limit presentation by schemes of finite presentation over an affine open of $S$ (Tag 00QN).
- Prove the fppf locality on the base and stability under arbitrary base change of the surjectivity property used in the proof of Tag 07WI, with the property convention of Tag 03YK.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Criteria for Representability, Lemma ([Tag 07WI](https://stacks.math.columbia.edu/tag/07WI)), Artin's Axioms, Section ([Tag 07XZ](https://stacks.math.columbia.edu/tag/07XZ)), and the surjectivity application in the proof of Proposition 98.17.1 ([Tag 07Y1](https://stacks.math.columbia.edu/tag/07Y1)).
