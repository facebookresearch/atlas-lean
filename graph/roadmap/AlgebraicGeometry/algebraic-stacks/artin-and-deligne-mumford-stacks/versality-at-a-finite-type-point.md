# Versality at a finite-type point

Let $S$ be a locally Noetherian scheme, let $U \to S$ be a morphism locally of finite type, and let $u_0 \in U$ be a finite-type point. Set $k=\kappa(u_0)$, the residue field at $u_0$. Let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids, let $x$ be an object over $U$, and let $x_0$ be its pullback along $\operatorname{Spec}(k) \to U$.

A point $u$ of a scheme $V$ is a **finite-type point** if the canonical morphism $\operatorname{Spec}(\kappa(u)) \to V$ is of finite type, where $\kappa(u)$ is the residue field at $u$.

The object $x$ corresponds, by the $2$-Yoneda lemma, to a $1$-morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$. It induces a morphism of predeformation categories

$$
\hat{x} \colon
\mathcal{F}_{(\mathrm{Sch}/U)_{\mathrm{fppf}},k,u_0}
\longrightarrow
\mathcal{F}_{\mathcal{X},k,x_0}
$$

over the base category $\mathcal{C}_\Lambda$, where $\Lambda$ is the ring of an affine neighborhood in $S$ as in the predeformation-category construction, and $u_0$ in the source denotes the object $\operatorname{Spec}(k) \to U$.

The functor $\hat{x}$ is induced by the $1$-morphism $x$ corresponding to the object $x$ under the $2$-Yoneda lemma: it sends an object $\alpha \colon u_0 \to u$ of the source predeformation category to $x(\alpha) \colon x(u_0) \to x(u)$, with $x(u_0)$ identified with $x_0$.

The object $x$ is **versal at $u_0$** if $\hat{x}$ is smooth as a morphism of categories cofibered in groupoids.

## Depends on

- [The 2-Yoneda lemma for fibered categories](../fibered-categories-and-stacks/two-yoneda-lemma-for-fibered-categories.md)
- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)

## Expansion

Proof steps:

- Define finite-type points.
- State the finite-type composition result for the residue-field morphism to the base scheme.
- State the $2$-Yoneda correspondence between objects and $1$-morphisms.
- Construct the induced morphism of predeformation categories for a $1$-morphism.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, map [Tag 07XE](https://stacks.math.columbia.edu/tag/07XE) and Definition [Tag 07XF](https://stacks.math.columbia.edu/tag/07XF).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Morphisms*, Definition [Tag 02J1](https://stacks.math.columbia.edu/tag/02J1).
- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, the paragraph defining the induced functor, [Tag 07WJ](https://stacks.math.columbia.edu/tag/07WJ).
