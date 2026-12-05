# A pre-cohesive presheaf topos is a quality type or sufficiently cohesive

Let $\mathcal E$ be a presheaf topos whose canonical morphism
$p:\mathcal E\to\mathbf{Set}$ is pre-cohesive. Exactly one of the following holds:
$p$ is a quality type; $p$ is sufficiently cohesive.

The result is for arbitrary pre-cohesive presheaf toposes, not only a chosen presentation
whose idempotents were initially split. The base is the nondegenerate topos of all sets.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Quality type of a pre-cohesive structure](../categories-of-cohesion/quality-type.md)
- [Sufficiently cohesive category](../categories-of-cohesion/sufficient-cohesion.md)

## Proof depends on

- [Sufficient cohesion of a pre-cohesive presheaf topos](presheaf-sufficient-cohesion-criterion.md)
- [Quality types among pre-cohesive presheaf toposes](presheaf-quality-type-criterion.md)
- [A sufficiently cohesive quality type has an inconsistent base](../categories-of-cohesion/sufficiently-cohesive-quality-type.md)
- [Pre-cohesive presheaf toposes](pre-cohesive-presheaf-toposes.md)
- [Functor-category equivalence for idempotent completion](../../../constructions-of-categories/idempotent-completion/functor-extension-equivalence.md)
- [Karoubi envelope](../../../constructions-of-categories/idempotent-completion/karoubi-envelope.md)

## Proof idea

For a presentation $\mathcal E\simeq[\mathcal C^{\mathrm{op}},\mathbf{Set}]$, use the
idempotent-complete presentation $\operatorname{Kar}(\mathcal C^{\mathrm{op}})^{\mathrm{op}}$.
The extension equivalence applies because an idempotent of a set splits through its image;
dualizing the Karoubi splittings gives completeness of the opposite category. The presheaf
characterisation then supplies a terminal object and a point in each presenting object,
so the two presheaf criteria apply.

## Sources

- M. Menni, *Continuous cohesion over sets*, TAC 29 (2014), 542–568,
  Corollary 4.6. [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
