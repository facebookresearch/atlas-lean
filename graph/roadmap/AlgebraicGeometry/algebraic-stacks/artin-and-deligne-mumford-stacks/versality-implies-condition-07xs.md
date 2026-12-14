# Versality at finite-type points implies condition 07XS

Let $S$ be a locally Noetherian scheme, let $\mathcal{X}$ be a category fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, let $U$ be a scheme locally of finite type over $S$, and let $x$ be an object of $\mathcal{X}$ over $U$.

If $x$ is versal at every finite-type point of $U$ and $\mathcal{X}$ satisfies the Rim–Schlessinger condition (RS), then the induced morphism

$$
x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \longrightarrow \mathcal{X}
$$

satisfies condition [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).

For a $1$-morphism $g \colon \mathcal{A} \to \mathcal{B}$ of categories fibered in groupoids over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, condition 07XS means that, for every field $k$ of finite type over $S$ and every object $a_0 \in \operatorname{Ob}(\mathcal{A}_{\operatorname{Spec}(k)})$, the induced map of predeformation categories

$$
\mathcal{F}_{\mathcal{A},k,a_0} \longrightarrow \mathcal{F}_{\mathcal{B},k,g(a_0)}
$$

is smooth.

## Depends on

- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)

## Proof depends on

- Finite-type points and the finite residue-field extension in Morphisms, Section [Tag 01T9](https://stacks.math.columbia.edu/tag/01T9).
- Versality under change of field, Lemma [Tag 07XG](https://stacks.math.columbia.edu/tag/07XG).

## Expansion

The definition of condition 07XS and the definition of versality remain prerequisites. Expand the finite-type-point and residue-field assertions of Tag 01T9 and the change-of-field lemma Tag 07XG. The conclusion here is condition 07XS.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XT](https://stacks.math.columbia.edu/tag/07XT).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section [Tag 07XP](https://stacks.math.columbia.edu/tag/07XP), equation [Tag 07XS](https://stacks.math.columbia.edu/tag/07XS).
