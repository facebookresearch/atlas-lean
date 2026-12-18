# Well-nigh affine algebraic stacks

Call an [algebraic stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) $\mathcal{X}$ *well-nigh affine* when it admits a morphism $U \to \mathcal{X}$ from an affine scheme $U$ that is finite, flat, surjective, and of finite presentation.

## Depends on

- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)
- [Properties of morphisms of algebraic stacks smooth-local on source and target](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)

## Proof depends on

None.

## Expansion

- Define a flat morphism $f \colon \mathcal{X} \to \mathcal{Y}$ of algebraic stacks as a morphism such that for some smooth surjective $V \to \mathcal{Y}$ from a scheme and smooth surjective $W \to \mathcal{X} \times_{\mathcal{Y}} V$ from a scheme, the induced morphism of schemes $W \to V$ is [flat](../../schemes-and-morphisms/flat-morphism-of-schemes.md) (using [smooth-local properties of morphisms of algebraic stacks](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)) (The Stacks project authors, 2026, Tag 06PW, Definition 101.25.1; Tag 06FM, Lemma 101.16.1).
- Define a finite morphism $f \colon \mathcal{X} \to \mathcal{Y}$ of algebraic stacks as a morphism representable by [algebraic spaces](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) whose base change along every morphism $T \to \mathcal{Y}$ from a scheme is a finite morphism of algebraic spaces (The Stacks project authors, 2026, Tag 04XB, Section 100.3).
- Define a morphism $f \colon \mathcal{X} \to \mathcal{Y}$ of algebraic stacks of finite presentation as a morphism that is quasi-compact, quasi-separated, and locally of finite presentation (for some smooth surjective $V \to \mathcal{Y}$ from a scheme and smooth surjective $W \to \mathcal{X} \times_{\mathcal{Y}} V$ from a scheme, $W \to V$ is locally of finite presentation) (The Stacks project authors, 2026, Tag 06Q2, Definition 101.27.1; Tag 06FM, Lemma 101.16.1).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Definition ([Tag 0DUL](https://stacks.math.columbia.edu/tag/0DUL)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, Definition 101.25.1 ([Tag 06PW](https://stacks.math.columbia.edu/tag/06PW)), Lemma 101.16.1 ([Tag 06FM](https://stacks.math.columbia.edu/tag/06FM)), and Definition 101.27.1 ([Tag 06Q2](https://stacks.math.columbia.edu/tag/06Q2)); Properties of Stacks, Section 100.3 ([Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)).
