# Artin's criterion for algebraicity of stacks

Over a locally Noetherian scheme $S$ whose local rings at finite-type points are G-rings, a category fibered in groupoids $\mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ with representable diagonal (or representable double diagonal $\Delta_\Delta$) satisfying Artin's axioms `[-1]` through `[5]` is an algebraic stack.

Let $S$ be a locally Noetherian scheme such that for every finite-type point $s \in S$ the local ring $\mathcal{O}_{S, s}$ is a G-ring. Let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. Recall Artin's axioms (`Tag 07XJ`):

- `[-1]` the set-theoretic size bound on finite-type field points and their automorphism sets;
- `[0]` $\mathcal{X}$ is a stack in groupoids for the étale topology;
- `[1]` $\mathcal{X}$ is limit-preserving;
- `[2]` $\mathcal{X}$ satisfies the Rim–Schlessinger condition (RS);
- `[3]` the tangent spaces $T\mathcal{F}_{\mathcal{X}, k, x_0}$ and infinitesimal automorphism spaces $\operatorname{Inf}(\mathcal{F}_{\mathcal{X}, k, x_0})$ are finite-dimensional $k$-vector spaces for all finite-type fields $k$ over $S$ and $x_0 \in \operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})$;
- `[4]` the formal-approximation functor is an equivalence (in particular every formal object of $\mathcal{X}$ is effective); and
- `[5]` both $\mathcal{X}$ and its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ satisfy openness of versality.

**Theorem (Artin's criterion for algebraic stacks).**

**Representable diagonal version (`Tag 07Y4`).** If $\Delta \colon \mathcal{X} \to \mathcal{X} \times_S \mathcal{X}$ is representable by algebraic spaces, $\mathcal{X}$ satisfies axioms `[-1]`, `[0]`, `[1]`, `[2]`, `[3]`, every formal object of $\mathcal{X}$ is effective, and $\mathcal{X}$ satisfies openness of versality, then $\mathcal{X}$ is an algebraic stack.

**Double-diagonal version (`Tag 07Y5`).** If the double diagonal $\Delta_\Delta$ is representable by algebraic spaces and $\mathcal{X}$ satisfies axioms `[-1]` through `[5]` above, then $\Delta$ is representable by algebraic spaces and $\mathcal{X}$ is an algebraic stack.

## Expansion

Open steps:

- Expand the deformation-category results and existence of versal formal objects in Lemma Tag 07WU, Remark Tag 07WV, and Formal Deformation Theory, Lemma Tag 06IW, used in [Smooth neighborhood of a field-valued object](smooth-neighborhood-of-a-field-valued-object.md).
- Expand approximation and algebraization of effective versal formal objects over G-rings, Lemma Tag 07XH.
- Expand the proof prerequisites listed in [Versality at finite-type points gives smoothness on predeformation categories](versality-implies-condition-07xs.md), [Formal or representable smoothness gives smoothness on predeformation categories](smoothness-implies-condition-07xs.md), and [Smoothness on predeformation categories implies smoothness](condition-07xs-implies-smoothness.md).
- Expand the coproduct size bound, Sets, Lemma Tag 000R; the affine finite-presentation reduction, Criteria for Representability, Lemma Tag 07WI; and enough finite-type points, Morphisms, Lemma Tag 02J4, used in [Smooth atlas from field-valued neighborhoods](smooth-atlas-from-field-valued-neighborhoods.md).
- Expand the étale-stack criterion for algebraicity from a smooth surjective atlas, Criteria for Representability, Lemma Tag 076V, using axiom [0].
- Expand the transfer steps Tags 07WH, 04SI, 07WG, 0432, 05UI, 07XM, 07WQ, 07WR, 07X1, 07X2, 07X8, and 07X9 listed in [Representable diagonal from the double diagonal](representable-diagonal-from-double-diagonal.md).
- Expand the proof prerequisites of [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md).
- Establish the set-theoretic bound required when applying Criteria for Representability, Lemma Tag 07WH.

## Depends on

- [Categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Artin's axioms for a category fibered in groupoids](artins-axioms.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Effective formal objects](effective-formal-objects.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)
- [Openness of versality for a morphism](openness-of-versality-for-a-morphism.md)

## Proof depends on

- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)
- [Versality at a finite-type point](versality-at-a-finite-type-point.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Effective formal objects](effective-formal-objects.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Morphisms formally smooth on objects](morphisms-formally-smooth-on-objects.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Versality at finite-type points gives smoothness on predeformation categories](versality-implies-condition-07xs.md)
- [Formal or representable smoothness gives smoothness on predeformation categories](smoothness-implies-condition-07xs.md)
- [Smoothness on predeformation categories implies smoothness](condition-07xs-implies-smoothness.md)
- [Smooth neighborhood of a field-valued object](smooth-neighborhood-of-a-field-valued-object.md)
- [Smooth atlas from field-valued neighborhoods](smooth-atlas-from-field-valued-neighborhoods.md)
- [Representable diagonal from the double diagonal](representable-diagonal-from-double-diagonal.md)
- [Artin's axioms for a category fibered in groupoids](artins-axioms.md)
- The étale-stack criterion for algebraicity from a smooth surjective atlas, The Stacks Project (commit `a04446e57ec1`), Criteria for Representability, Lemma Tag 076V.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ)), Lemma ([Tag 07Y4](https://stacks.math.columbia.edu/tag/07Y4)), and Proposition ([Tag 07Y5](https://stacks.math.columbia.edu/tag/07Y5)).
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), Theorem 5.3, pp. 176–182.
- J. Hall and D. Rydh, [*Artin's criteria for algebraicity revisited*](https://doi.org/10.2140/ant.2019.13.749), Algebra Number Theory 13 (2019), no. 4, 749–796.
