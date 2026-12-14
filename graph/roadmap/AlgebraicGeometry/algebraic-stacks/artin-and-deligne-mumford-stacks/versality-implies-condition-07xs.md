# Versality at finite-type points gives smoothness on predeformation categories

Let $S$ be a locally Noetherian scheme, let $\mathcal{X}$ be a category fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, let $U$ be a scheme locally of finite type over $S$, and let $x$ be an object of $\mathcal{X}$ over $U$.

If $x$ is versal at every finite-type point of $U$ and $\mathcal{X}$ satisfies the Rim–Schlessinger condition (RS), then the induced morphism

$$
x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \longrightarrow \mathcal{X}
$$

induces smooth morphisms on predeformation categories at all finite-type field-valued objects.

For a $1$-morphism $g \colon \mathcal{A} \to \mathcal{B}$ of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, smoothness on predeformation categories at all finite-type field-valued objects means that, for every field $k$ of finite type over $S$ and every object $a_0 \in \operatorname{Ob}(\mathcal{A}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{A},k,a_0} \longrightarrow \mathcal{F}_{\mathcal{B},k,g(a_0)}
$$

is smooth.

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)

## Proof depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- Finite-type points and the finite residue-field extension in Morphisms, Section Tag 01T9.
- Versality under change of field, Lemma Tag 07XG.

## Expansion

Open steps:

- Expand the finite-type-point and finite residue-field extension assertions in Morphisms, Section Tag 01T9.
- Expand versality under change of field, Lemma Tag 07XG.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XT](https://stacks.math.columbia.edu/tag/07XT).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
