# Formal or representable smoothness gives smoothness on predeformation categories

Let $S$ be a locally Noetherian scheme and let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

If $f$ is formally smooth on objects, or if $f$ is representable by algebraic spaces and smooth, then $f$ induces smooth morphisms on predeformation categories at all finite-type field-valued objects.

Here smoothness on predeformation categories at all finite-type field-valued objects means that, for every field $k$ of finite type over $S$ and every object $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{X},k,x_0} \longrightarrow \mathcal{F}_{\mathcal{Y},k,f(x_0)}
$$

is smooth.

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Morphisms formally smooth on objects](morphisms-formally-smooth-on-objects.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Proof depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Morphisms formally smooth on objects](morphisms-formally-smooth-on-objects.md)
- Formal smoothness on deformation categories, Lemma Tag 07WK.

## Expansion

Proof steps:

- Expand formal smoothness on deformation categories, Lemma Tag 07WK.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XW](https://stacks.math.columbia.edu/tag/07XW).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
