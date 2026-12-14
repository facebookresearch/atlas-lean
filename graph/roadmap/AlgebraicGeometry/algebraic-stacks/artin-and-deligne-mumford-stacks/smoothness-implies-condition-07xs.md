# Formal or representable smoothness implies condition 07XS

Let $S$ be a locally Noetherian scheme and let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

If $f$ is formally smooth on objects, or if $f$ is representable by algebraic spaces and smooth, then $f$ satisfies condition [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).

Here condition 07XS means that, for every field $k$ of finite type over $S$ and every object $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{X},k,x_0} \longrightarrow \mathcal{F}_{\mathcal{Y},k,f(x_0)}
$$

is smooth.

## Depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Proof depends on

- Formal smoothness on deformation categories, Lemma [Tag 07WK](https://stacks.math.columbia.edu/tag/07WK).

## Expansion

The definitions of condition 07XS and formal smoothness on objects remain prerequisites. Expand Tag 07WK; Tag 07XW proves its assertion by referring to that lemma.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XW](https://stacks.math.columbia.edu/tag/07XW).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
