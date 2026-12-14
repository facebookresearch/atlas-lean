# Smoothness on predeformation categories implies smoothness

Let $S$ be a locally Noetherian scheme and let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. Assume that:

- $f$ is representable by algebraic spaces;
- $f$ induces smooth morphisms on predeformation categories at all finite-type field-valued objects;
- $\mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is limit-preserving on objects; and
- $\mathcal{Y}$ is limit-preserving.

Then $f$ is smooth.

Here smoothness on predeformation categories at all finite-type field-valued objects means that, for every field $k$ of finite type over $S$ and every object $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{X},k,x_0} \longrightarrow \mathcal{F}_{\mathcal{Y},k,f(x_0)}
$$

is smooth.

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Proof depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Formal or representable smoothness gives smoothness on predeformation categories](smoothness-implies-condition-07xs.md)
- Lifting along Artinian rings at a point, More on Morphisms, Lemma Tag 02HX.
- Relative representable properties, Algebraic Stacks, Definition Tag 03YK.
- Checking a property using affine schemes locally of finite presentation, Criteria for Representability, Lemma Tag 07WI.
- Limit preservation for algebraic spaces, Lemma Tag 07XN, and for fiber products, Lemma Tag 07XM.
- Base change and composition for smoothness on predeformation categories, Lemmas Tag 07XV and Tag 07XU.
- Enough finite-type points, Morphisms, Lemma Tag 02J4.

## Expansion

Proof steps:

- Define limit-preserving on objects.
- Expand lifting along Artinian rings at a point, More on Morphisms, Lemma Tag 02HX.
- Expand relative representable properties, Algebraic Stacks, Definition Tag 03YK.
- Expand the affine finite-presentation reduction, Criteria for Representability, Lemma Tag 07WI.
- Expand limit preservation for algebraic spaces, Lemma Tag 07XN, and for fiber products, Lemma Tag 07XM.
- Expand base change and composition for smoothness on predeformation categories, Lemmas Tag 07XV and Tag 07XU.
- Expand enough finite-type points, Morphisms, Lemma Tag 02J4.
- Expand formal smoothness on deformation categories, Lemma Tag 07WK, used in [Formal or representable smoothness gives smoothness on predeformation categories](smoothness-implies-condition-07xs.md).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XX](https://stacks.math.columbia.edu/tag/07XX).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
