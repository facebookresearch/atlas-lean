# Pre-cohesive presheaf toposes and their dichotomy

Let $\mathcal C$ be a small category, $\widehat{\mathcal C}=[\mathcal C^{\mathrm{op}},
\mathbf{Set}]$, and $p:\widehat{\mathcal C}\to\mathbf{Set}$ its canonical geometric morphism.
The inverse image is the constant-presheaf functor, the direct image is global sections, and
$p_!$ is the colimit functor.

1. If idempotents split in $\mathcal C$, then $p$ is pre-cohesive if and only if $\mathcal C$
   has a terminal object $1$ and every $C\in\mathcal C$ has a point $1\to C$.
2. For any small $\mathcal C$ with a terminal object and a point in every object, $p$ is
   pre-cohesive. Moreover:
   - $p$ is sufficiently cohesive if and only if some object has two distinct points;
   - $p$ is a quality type if and only if the terminal object is also initial, that is,
     $\mathcal C$ has a zero object.
3. For any presheaf topos whose canonical morphism to $\mathbf{Set}$ is pre-cohesive, exactly
   one of sufficient cohesion and quality type holds.

In part 1 an idempotent $e:C\to C$ splits when $e=ir$ with $r:C\to D$, $i:D\to C$ and
$ri=1_D$. The splitting hypothesis belongs to the necessity statement in part 1, not to
part 2. A point is a morphism from the terminal object; having a terminal object alone does
not assert the existence of such points in all objects.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)
- [Quality type](../categories-of-cohesion/quality-type.md)
- [Geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/geometric-morphism.md)

## Proof depends on

- [Bounded PLC Set-toposes](../punctual-local-connectedness/punctually-locally-connected-toposes-over-sets.md)
- [PLC is totally connected exactly when points equal pieces](../punctual-local-connectedness/plc-totally-connected-iff-points-equal-pieces.md)
- [A sufficiently cohesive quality type has an inconsistent base](../categories-of-cohesion/sufficiently-cohesive-quality-type.md)

## Sources

- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29 (2014),
  542–568, Proposition 4.1, Proposition 4.5 and Corollary 4.6, with their proofs.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
