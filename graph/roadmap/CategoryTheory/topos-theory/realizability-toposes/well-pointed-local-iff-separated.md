# A local category is well-pointed exactly when its objects are separated

Let $\mathcal C$ be a [local category](local-categories.md), with global-sections functor $\Gamma$ and unit $\eta_C\colon C \to \nabla\Gamma C$.

**Lemma (Frey).** The following are equivalent:

1. $\mathcal C$ is well-pointed, that is, $\Gamma$ is faithful;
2. every dense arrow of $\mathcal C$ is a monomorphism;
3. every object of $\mathcal C$ is separated.

If $\mathcal C$ has a generic object $G$, they are also equivalent to:

4. $G$ is separated.

## Depends on

- [Local categories](local-categories.md)

## Proof depends on

None.

## Expansion

A good expansion adds pages for four facts. Three are facts of category theory, each available in Mathlib: faithful functors reflect monomorphisms ([`CategoryTheory.Functor.reflectsMonomorphisms_of_faithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/EpiMono.lean#L158 "CategoryTheory.Functor.reflectsMonomorphisms_of_faithful")); an adjunction's unit is a monomorphism at every object exactly when its left adjoint is faithful ([`CategoryTheory.Adjunction.unit_mono_of_L_faithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/FullyFaithful.lean#L54 "CategoryTheory.Adjunction.unit_mono_of_L_faithful") and [`CategoryTheory.Adjunction.faithful_L_of_mono_unit_app`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/FullyFaithful.lean#L121 "CategoryTheory.Adjunction.faithful_L_of_mono_unit_app")); and a pullback of a monomorphism is a monomorphism ([`CategoryTheory.Limits.pullback.snd_of_mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Mono.lean#L129 "CategoryTheory.Limits.pullback.snd_of_mono")). The fourth is that the unit $\eta_C\colon C \to \nabla\Gamma C$ of the adjunction $\Gamma \dashv \nabla$ is dense at every object $C$ (the remark before Definition 3.3, p. 8).

## Sources

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified); read in [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2), whose numbering and pages are cited: Lemma 3.5 and its proof, p. 9.
