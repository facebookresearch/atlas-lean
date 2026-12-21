# Categorical and coarse moduli spaces of algebraic stacks

A categorical moduli space $f \colon \mathcal{X} \to Y$ of an algebraic stack $\mathcal{X}$ is a morphism to an algebraic space $Y$ that is initial for morphisms to algebraic spaces; it is uniform if this universal property is preserved under arbitrary flat base change $Y' \to Y$, and a coarse moduli space if in addition $f$ induces bijections on geometric points.

Let $\mathcal{X}$ be an algebraic stack over a base scheme $S$, and let $f \colon \mathcal{X} \to Y$ be a morphism from $\mathcal{X}$ to an algebraic space $Y$ over $S$.

**Definition (Categorical, uniform, and coarse moduli spaces).**

1. (**Categorical moduli space**) The morphism $f \colon \mathcal{X} \to Y$ is a **categorical moduli space** if for every algebraic space $W$ over $S$, precomposition with $f$ induces a bijection between morphisms $Y \to W$ and isomorphism classes of $1$-morphisms $\mathcal{X} \to W$ (every $1$-morphism $\mathcal{X} \to W$ factors uniquely through $f$).
2. (**Uniform categorical moduli space**) The morphism $f \colon \mathcal{X} \to Y$ is a **uniform categorical moduli space** if for every flat morphism of algebraic spaces $Y' \to Y$, the base change $f' \colon Y' \times_Y \mathcal{X} \to Y'$ is a categorical moduli space.
3. (**Coarse moduli space**) The morphism $f \colon \mathcal{X} \to Y$ is a **coarse moduli space** if it is a categorical moduli space and for every algebraically closed field $\Omega$, the induced map $|\mathcal{X}(\Omega)| / {\cong} \to Y(\Omega)$ on isomorphism classes of $\Omega$-points is bijective.

By Yoneda's lemma, a categorical (hence coarse) moduli space $f \colon \mathcal{X} \to Y$, if it exists, is unique up to unique isomorphism over $S$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 0DUG](https://stacks.math.columbia.edu/tag/0DUG)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Definition 11.1.1.
- S. Keel and S. Mori, [*Quotients by groupoids*](https://doi.org/10.2307/2951828), Ann. of Math. (2) 145 (1997), no. 1, 193–213.
