# Continuity of pre-cohesive presheaf toposes

Let $p:\mathcal E\to\mathbf{Set}$ be the canonical geometric morphism of a presheaf topos,
and assume $p$ is pre-cohesive. Then the following conditions are equivalent:

1. $p$ satisfies Continuity;
2. $p$ satisfies mono-continuity;
3. the canonical points-to-pieces transformation $\theta:p_*\to p_!$ is an isomorphism,
   so $p$ is a quality type.

Consequently a sufficiently cohesive pre-cohesive presheaf topos over $\mathbf{Set}$
satisfies neither Continuity nor mono-continuity. Epi-continuity is not substituted for
mono-continuity in this obstruction. The base is all sets, not finite sets.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Continuity](continuity-axiom.md)
- [Mono-continuity](mono-continuity.md)
- [Quality type](../categories-of-cohesion/quality-type.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)

## Proof depends on

- [A pre-cohesive presheaf topos is a quality type or sufficiently cohesive](presheaf-quality-or-sufficient-cohesion.md)
- [The spear obstructs mono-continuity in sufficiently cohesive presheaf toposes](spear-obstruction-to-mono-continuity.md)
- [A sufficiently cohesive quality type has an inconsistent base](../categories-of-cohesion/sufficiently-cohesive-quality-type.md)

## Sources

- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29 (2014),
  542–568, Proposition 7.3 and Theorem 7.4.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, the paragraph following Proposition 3.4, which strengthens both results
  to mono-continuity. [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
