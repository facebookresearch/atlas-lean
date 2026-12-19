# Projection formula for finite locally free modules

Let $f : X \to Y$ be a morphism of ringed spaces, let $\mathcal{F}$ be an
$\mathcal{O}_X$-module, and let $\mathcal{E}$ be an $\mathcal{O}_Y$-module that is
finite locally free on $Y$. For every $q \geq 0$ there is an isomorphism

$$
\mathcal{E} \otimes_{\mathcal{O}_Y} R^q f_*\mathcal{F}
\longrightarrow
R^q f_*(f^*\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{F}).
$$

There is also an isomorphism in the [derived category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md) $D^+(Y)$, functorial in $\mathcal{F}$,

$$
\mathcal{E} \otimes_{\mathcal{O}_Y} Rf_*\mathcal{F}
\longrightarrow
Rf_*(f^*\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{F}).
$$

## Depends on

- [The derived category of an abelian category](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category.md)

## Proof depends on

None.

## Expansion

- Prove that for an injective $\mathcal{O}_X$-module $\mathcal{I}$ and a finite locally free $\mathcal{O}_X$-module $\mathcal{E}$ on a ringed space $X$, the module $\mathcal{E} \otimes_{\mathcal{O}_X} \mathcal{I}$ is injective (Stacks Project, Tag 01E7).
- Define a morphism of ringed spaces (Stacks Project, Tag 0091).
- Define an $\mathcal{O}_X$-module on a ringed space (Stacks Project, Tag 0077).
- Define a finite locally free module (Stacks Project, Tag 01C6).
- Define the tensor product of modules on a ringed space (Stacks Project, Tag 01CA).
- Define the pullback $f^*$ of modules (Stacks Project, Tag 0095).
- Define the direct image $f_*$ of modules (Stacks Project, Tag 0095).
- Define the higher direct images $R^q f_*$ (Stacks Project, Tag 01DZ).
- Define the derived direct image $Rf_*$ (Stacks Project, Tag 01DZ).

## Sources

- The Stacks Project, [Tag 01E8](https://stacks.math.columbia.edu/tag/01E8).
