# Artin's axioms for a category fibered in groupoids

Let $S$ be a locally Noetherian scheme and let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids. For an $S$-scheme $V$, write $\mathcal{X}_V$ for its fiber category, $\operatorname{Ob}$ for the objects of a category, $\operatorname{Arrows}$ for all its arrows, and $\cong$ for isomorphism of objects.

**Artin's axioms** for $\mathcal{X}$ are the following seven conditions.

- **[-1]** The supremum of the cardinalities $|\operatorname{Ob}(\mathcal{X}_{\operatorname{Spec}(k)})/\cong|$ and $|\operatorname{Arrows}(\mathcal{X}_{\operatorname{Spec}(k)})|$, as $k$ ranges over all fields with a finite-type morphism $\operatorname{Spec}(k) \to S$, is $\leq$ the size of some object of $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.
- **[0]** $\mathcal{X}$ is a stack in groupoids for the étale topology.
- **[1]** $\mathcal{X}$ is limit preserving.
- **[2]** $\mathcal{X}$ satisfies the Rim–Schlessinger condition (RS).
- **[3]** For every field $k$ of finite type over $S$ and every object $x_0$ over $\operatorname{Spec}(k)$, the tangent space $T\mathcal{F}_{\mathcal{X},k,x_0}$ and the infinitesimal-automorphism space $\operatorname{Inf}(\mathcal{F}_{\mathcal{X},k,x_0})$ of the predeformation category $\mathcal{F}_{\mathcal{X},k,x_0}$ are finite dimensional.
- **[4]** The approximation functor is an equivalence.
- **[5]** Both $\mathcal{X}$ and its diagonal $\Delta \colon \mathcal{X} \to \mathcal{X} \times \mathcal{X}$ satisfy openness of versality.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Limit-preserving categories fibered in groupoids](limit-preserving-categories-fibered-in-groupoids.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Strong Rim–Schlessinger condition for algebraic stacks](rim-schlessinger-condition-for-algebraic-stacks.md)
- [Formal objects of a category fibered in groupoids](formal-objects-of-a-category-fibered-in-groupoids.md)
- [Effective formal objects](effective-formal-objects.md)
- [Openness of versality for a category](openness-of-versality-for-a-category.md)
- [Openness of versality for a morphism](openness-of-versality-for-a-morphism.md)

## Expansion

Open steps:

- Define the set-theoretic size of an object of the base site used in the cardinality bound.
- Define stacks in groupoids for the étale topology.
- Define the tangent space and infinitesimal-automorphism space of a predeformation category.
- Construct the approximation functor, including its domain, codomain, and action on objects and morphisms.
- Define the product of categories fibered in groupoids over the base site and its diagonal morphism.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, Section “Axioms”, [Tag 07XJ](https://stacks.math.columbia.edu/tag/07XJ), with cross-references to the tangent space [Tag 07WZ](https://stacks.math.columbia.edu/tag/07WZ), infinitesimal automorphisms [Tag 07X0](https://stacks.math.columbia.edu/tag/07X0), and approximation functor [Tag 07X6](https://stacks.math.columbia.edu/tag/07X6).
