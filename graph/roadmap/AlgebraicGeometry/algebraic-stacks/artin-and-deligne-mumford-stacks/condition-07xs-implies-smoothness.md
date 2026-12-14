# Condition 07XS implies smoothness

Let $S$ be a locally Noetherian scheme and let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. Assume that:

- $f$ is representable by algebraic spaces;
- $f$ satisfies condition [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS);
- $\mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is limit-preserving on objects; and
- $\mathcal{Y}$ is limit-preserving.

Then $f$ is smooth.

Here condition 07XS means that, for every field $k$ of finite type over $S$ and every object $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{X},k,x_0} \longrightarrow \mathcal{F}_{\mathcal{Y},k,f(x_0)}
$$

is smooth.

## Depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Proof depends on

- [Formal or representable smoothness implies condition 07XS](smoothness-implies-condition-07xs.md)
- Lifting along Artinian rings at a point, More on Morphisms, Lemma [Tag 02HX](https://stacks.math.columbia.edu/tag/02HX).
- Relative representable properties, Algebraic Stacks, Definition [Tag 03YK](https://stacks.math.columbia.edu/tag/03YK).
- Checking a property using affine schemes locally of finite presentation, Criteria for Representability, Lemma [Tag 07WI](https://stacks.math.columbia.edu/tag/07WI).
- Limit preservation for algebraic spaces, Lemma [Tag 07XN](https://stacks.math.columbia.edu/tag/07XN), and for fiber products, Lemma [Tag 07XM](https://stacks.math.columbia.edu/tag/07XM).
- Base change and composition for condition 07XS, Lemmas [Tag 07XV](https://stacks.math.columbia.edu/tag/07XV) and [Tag 07XU](https://stacks.math.columbia.edu/tag/07XU).
- Enough finite-type points, Morphisms, Lemma [Tag 02J4](https://stacks.math.columbia.edu/tag/02J4).

## Expansion

The definition of condition 07XS remains a prerequisite. Expand the cited steps Tags 02HX, 03YK, 07WI, 07XN, 07XM, 07XV, 07XU, and 02J4, together with the outstanding dependency of Tag 07XW. Keep the source's distinction between limit preservation on objects for the source and limit preservation for the target.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XX](https://stacks.math.columbia.edu/tag/07XX).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
