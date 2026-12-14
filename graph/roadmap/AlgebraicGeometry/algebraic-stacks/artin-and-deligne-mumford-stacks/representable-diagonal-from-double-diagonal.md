# Representable diagonal from the double diagonal

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Write $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ for its diagonal. Assume that:

- the double diagonal

$$
\Delta_\Delta \colon \mathcal{X} \longrightarrow
\mathcal{X} \times_{\mathcal{X} \times_S \mathcal{X}} \mathcal{X}
$$

is representable by algebraic spaces;
- $\mathcal{X}$ satisfies Artin's axioms $[-1]$, $[0]$, $[1]$, $[2]$, $[3]$, $[4]$, and $[5]$ of [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ); and
- $\mathcal{O}_{S,s}$ is a G-ring for every finite-type point $s \in S$.

Then $\Delta$ is representable by algebraic spaces.

## Depends on

- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)
- [Openness of versality for a morphism](openness-of-versality-for-a-morphism.md)

## Proof depends on

- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- Checking representability using affine schemes locally of finite presentation, Criteria for Representability, Lemma [Tag 07WH](https://stacks.math.columbia.edu/tag/07WH).
- The isomorphism category as a 2-fiber product, Stacks, Lemma [Tag 04SI](https://stacks.math.columbia.edu/tag/04SI).
- Representability from a second diagonal, Criteria for Representability, Lemma [Tag 07WG](https://stacks.math.columbia.edu/tag/07WG).
- Stacks in setoids and their étale sheaf property, Stacks, Lemmas [Tag 0432](https://stacks.math.columbia.edu/tag/0432) and [Tag 05UI](https://stacks.math.columbia.edu/tag/05UI).
- Limit preservation for fiber products, Lemma [Tag 07XM](https://stacks.math.columbia.edu/tag/07XM).
- The Rim–Schlessinger condition for algebraic stacks and fiber products, Lemmas [Tag 07WQ](https://stacks.math.columbia.edu/tag/07WQ) and [Tag 07WR](https://stacks.math.columbia.edu/tag/07WR).
- Finite-dimensional deformation spaces for fiber products, Lemmas [Tag 07X1](https://stacks.math.columbia.edu/tag/07X1) and [Tag 07X2](https://stacks.math.columbia.edu/tag/07X2).
- Effectiveness and its behavior under fiber products, Lemmas [Tag 07X8](https://stacks.math.columbia.edu/tag/07X8) and [Tag 07X9](https://stacks.math.columbia.edu/tag/07X9).
- Openness of versality for the diagonal, the diagonal portion of axiom [5], [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ).

## Expansion

Expand the cited steps Tags 07WH, 04SI, 07WG, 0432, 05UI, 07XM, 07WQ, 07WR, 07X1, 07X2, 07X8, and 07X9, and the outstanding proof dependencies of the algebraic-space criterion Tag 07Y1.

The auxiliary category in the source is

$$
\mathcal{Y} =
\mathcal{X} \times_{\Delta,\,\mathcal{X}\times_S\mathcal{X},\,y}
(\mathrm{Sch}/V)_{\mathrm{fppf}},
$$

where $V$ is an affine scheme locally of finite presentation over $S$ and $y$ is an object of $\mathcal{X}\times_S\mathcal{X}$ over $V$. The remaining prerequisites include the cited statements used for its functor of isomorphism classes and the axioms of Tag 07XJ.

The set-theoretic bound required in applying Tag 07WH remains open: the proof of Tag 07Y5 explicitly omits its details.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, proof of Proposition [Tag 07Y5](https://stacks.math.columbia.edu/tag/07Y5), [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ).
