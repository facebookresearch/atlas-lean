# Corepresentability in a presentable infinity-category

For a presentable infinity-category C, a functor F:C → S is corepresentable if and only if it is accessible and preserves small limits. Corepresentable means naturally equivalent to Map_C(c,−) for some object c.

## Proof sketch

Choose a regular cardinal for accessibility and consider the small compact-object part of the left fibration classified by F. Limit preservation produces a limiting lift; accessibility makes its restriction a retract of a representable. Idempotent completeness of the compact subcategory and the Yoneda theorem identify that retract with a representable, whose extension gives F.

## Depends on

- [Presentable infinity-category](../../presentable-infinity-category.md)
- [Accessible functor of infinity-categories](../../accessible-infinity-functor.md)
- [Limit in an infinity-category](../../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Mapping Space](../../../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../../../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Kappa-compact object in an infinity-category](../../kappa-compact-object.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.2.7, complete proof.
