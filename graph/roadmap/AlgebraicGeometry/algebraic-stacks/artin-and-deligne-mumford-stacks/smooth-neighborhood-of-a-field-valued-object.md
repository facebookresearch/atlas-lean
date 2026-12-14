# Smooth neighborhood of a field-valued object

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Let $k$ be a finite-type field over $S$ and let $x_0$ be an object of $\mathcal{X}$ over $\operatorname{Spec}(k)$, with image $s \in S$. Assume that:

- the diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ is representable by algebraic spaces;
- $\mathcal{X}$ satisfies Artin's axioms $[1]$, $[2]$, and $[3]$;
- every formal object of $\mathcal{X}$ is effective;
- $\mathcal{X}$ satisfies openness of versality; and
- $\mathcal{O}_{S,s}$ is a G-ring.

There exist a scheme $U$ with a finite-type morphism $U \to S$, an object $x$ of $\mathcal{X}$ over $U$, and a finite-type point $u_0 \in U$ whose residue field is $k$, such that

$$
x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \longrightarrow \mathcal{X}
$$

is smooth and $x|_{u_0} \cong x_0$.

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Artin's axioms for a category fibered in groupoids](artins-axioms.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Effective formal objects](effective-formal-objects.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)

## Proof depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Effective formal objects](effective-formal-objects.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Versality at finite-type points gives smoothness on predeformation categories](versality-implies-condition-07xs.md)
- [Smoothness on predeformation categories implies smoothness](condition-07xs-implies-smoothness.md)
- Deformation categories and their consequences, Lemma Tag 07WU and Remark Tag 07WV.
- Existence of versal formal objects, Formal Deformation Theory, Lemma Tag 06IW.
- Approximation of a versal formal object, Lemma Tag 07XH.
- Limit preservation for algebraic spaces, Lemma Tag 07XN, used in the smoothness criterion.

## Expansion

Open steps:

- Expand the deformation-category results, Lemma Tag 07WU and Remark Tag 07WV.
- Expand existence of versal formal objects, Formal Deformation Theory, Lemma Tag 06IW.
- Expand approximation of a versal formal object, Lemma Tag 07XH, including algebraization of an effective versal formal object via Artin approximation over a G-ring.
- Expand limit preservation for algebraic spaces, Lemma Tag 07XN.
- Expand the proof prerequisites listed in [Versality at finite-type points gives smoothness on predeformation categories](versality-implies-condition-07xs.md) and [Smoothness on predeformation categories implies smoothness](condition-07xs-implies-smoothness.md).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, [Tag 07XY](https://stacks.math.columbia.edu/tag/07XY), [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ).
