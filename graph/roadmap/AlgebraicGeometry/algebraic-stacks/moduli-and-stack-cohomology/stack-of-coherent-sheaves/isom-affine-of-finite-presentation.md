# The Isom functor for flat modules with proper support is affine of finite presentation

Let $f\colon X\to B$ be a morphism of [algebraic spaces](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) of finite presentation. Let $\mathcal{F}$ and $\mathcal{G}$ be finitely presented $\mathcal{O}_X$-modules, flat over $B$, with support proper over $B$.

The [functor](../../../../CategoryTheory/categories-and-functors/functor.md) [$\mathit{Isom}(\mathcal{F},\mathcal{G})$](../../../not-yet-classified/general-stack-geometry/isom-presheaf.md) is an algebraic space affine and of finite presentation over $B$.

## Expansion

- Prove that if $f$ is of finite presentation and $\mathcal{G}$ is a finitely presented $\mathcal{O}_X$-module, flat over $B$, with support proper over $B$, then the functor $\mathit{Hom}(\mathcal{F},\mathcal{G})$ is an algebraic space affine over $B$, of finite presentation over $B$ when $\mathcal{F}$ is of finite presentation (Quot, Proposition 08K6).
- Prove that a section of a separated morphism of algebraic spaces is a closed immersion (Morphisms of Spaces, Lemma 03KP).
- Prove that a morphism $X\to Y$ of algebraic spaces over $Z$, with $X$ locally of finite presentation and $Y$ locally of finite type over $Z$, is locally of finite presentation (Morphisms of Spaces, Lemma 05WT).

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Isom Presheaf](../../../not-yet-classified/general-stack-geometry/isom-presheaf.md)
- [Quasi-coherent modules on an algebraic space](quasi-coherent-modules-on-an-algebraic-space.md)

## Proof depends on

None.

## Sources

- The Stacks Project (commit `a04446e57ec1`, 28 July 2026), *Quot*, Proposition ([Tag 08K9](https://stacks.math.columbia.edu/tag/08K9)).
