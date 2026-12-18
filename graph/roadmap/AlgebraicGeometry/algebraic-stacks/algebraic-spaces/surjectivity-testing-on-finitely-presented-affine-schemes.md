# Surjectivity testing on affine schemes locally of finite presentation

Let $S$ be a scheme, let $F : (\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{opp}} \to \mathrm{Set}$ be a limit-preserving [functor](../../../CategoryTheory/categories-and-functors/functor.md) on the big [fppf](../../grothendieck-topologies/fppf-topology-on-schemes.md) site, and let $U$ be an $S$-scheme. Limit preservation means that for every directed inverse system of affine $S$-schemes with limit $T = \varprojlim_i T_i$, the canonical map $\varinjlim_i F(T_i) \to F(T)$ is [bijective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md). Let $f : U \to F$ be a smooth morphism representable by [algebraic spaces](algebraic-space-fppf-sheaf-definition.md).

Assume that for every affine $S$-scheme $V$ locally of finite presentation over $S$ and every $y \in F(V)$, the morphism of algebraic spaces

$$
U \times_{F,y} V \longrightarrow V
$$

is surjective. Then $f$ is surjective.

## Expansion

- Define a transformation $a:F\to G$ of functors on $(\mathit{Sch}/S)_{fppf}$ that is representable by algebraic spaces to be smooth when for every scheme $U$ and every $y\in G(U)$ the morphism of algebraic spaces $F\times_{G,y}U\to U$ is smooth (The Stacks Project, Algebraic Stacks, Definition 03YK).
- Define a morphism of algebraic spaces $f:X\to Y$ to be smooth when there are a scheme $V$ with a surjective [étale morphism](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $V\to Y$ and a scheme $U$ with a surjective étale morphism $U\to X\times_YV$ such that the composite $U\to V$ is a [smooth morphism of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) (The Stacks Project, Morphisms of Spaces, Definition 03ZC).
- Define a morphism of algebraic spaces $f:X\to Y$ to be surjective when the map $|f|:|X|\to|Y|$ of associated [topological spaces](../../../Topology/topological-spaces/topological-space.md) is surjective (The Stacks Project, Morphisms of Spaces, Definition 03ME).
- Prove that every algebra $A$ over a ring $R$ is a directed colimit of $R$-algebras of finite presentation (The Stacks project authors, 2026, Tag 00QN).
- Prove that a morphism $f : X \to Y$ of algebraic spaces is surjective if its base change along each member of an fppf covering $\{Y_i \to Y\}$ is surjective (The Stacks project authors, 2026, Tag 041Q).
- Prove that every base change of a surjective morphism of algebraic spaces is surjective (The Stacks project authors, 2026, Tag 03MH).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Criteria for Representability, Lemma ([Tag 07WI](https://stacks.math.columbia.edu/tag/07WI)), Artin's Axioms, Section ([Tag 07XZ](https://stacks.math.columbia.edu/tag/07XZ)), and the surjectivity application in the proof of Proposition 98.16.1 ([Tag 07Y1](https://stacks.math.columbia.edu/tag/07Y1)).
