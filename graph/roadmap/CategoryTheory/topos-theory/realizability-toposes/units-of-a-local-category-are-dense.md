# The units of a local category are dense

Let $\mathcal C$ be a [local category](local-categories.md), with global-sections functor $\Gamma = \mathcal C(1, -)$, its right adjoint $\nabla$, and the unit $\eta_C\colon C \to \nabla\Gamma C$ of the [adjunction](../../adjunctions-and-kan-extensions/adjunction.md) $\Gamma \dashv \nabla$.

**Lemma.** For every object $C$ of $\mathcal C$, the arrow $\eta_C$ is dense: $\Gamma\eta_C\colon \Gamma C \to \Gamma\nabla\Gamma C$ is a bijection.

## Depends on

- [Local categories](local-categories.md)
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md), for a triangle identity and the description of the bijections through the counit.

## Expansion

A good expansion adds a page for the fact that the counit $\Gamma\nabla I \to I$ of $\Gamma \dashv \nabla$ is a bijection for every set $I$, which the source shows on p. 8.

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: the source shows that $\Gamma \dashv \nabla$ is a reflection after Definition 3.2, p. 8, and states that the units are dense, without further argument, in the proof of Lemma 3.5, p. 9. The argument from the reflection is derived here.
