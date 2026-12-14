# Versality at a finite-type point

Let $S$ be a locally Noetherian scheme, let $U \to S$ be a morphism locally of finite type, and let $u_0 \in U$ be a finite-type point. Set $k=\kappa(u_0)$, the residue field at $u_0$; the composite $\operatorname{Spec}(k) \to S$ is of finite type. Let $p \colon \mathcal{X} \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ be a category fibered in groupoids, let $x$ be an object over $U$, and let $x_0$ be its pullback along $\operatorname{Spec}(k) \to U$.

The object $x$ corresponds, by the $2$-Yoneda lemma, to a $1$-morphism $x \colon (\mathrm{Sch}/U)_{\mathrm{fppf}} \to \mathcal{X}$. It induces a morphism of predeformation categories

$$
\hat{x} \colon
\mathcal{F}_{(\mathrm{Sch}/U)_{\mathrm{fppf}},k,u_0}
\longrightarrow
\mathcal{F}_{\mathcal{X},k,x_0}
$$

over the base category $\mathcal{C}_\Lambda$, where $\Lambda$ is the ring of an affine neighborhood in $S$ as in the predeformation-category construction, and $u_0$ in the source denotes the object $\operatorname{Spec}(k) \to U$.

The object $x$ is **versal at $u_0$** if $\hat{x}$ is smooth as a morphism of categories cofibered in groupoids.

## Depends on

- [Characterization of categories fibered in groupoids](../fibered-categories-and-stacks/category-fibered-in-groupoids-characterization.md)
- [Predeformation category of a field-valued object](predeformation-category-of-a-field-valued-object.md)
- [Smooth morphisms of categories cofibered in groupoids](smooth-morphism-of-categories-cofibered-in-groupoids.md)

## Expansion

Open steps:

- Define finite-type points.
- State the finite-type composition result for the residue-field morphism to the base scheme.
- State the $2$-Yoneda correspondence between objects and $1$-morphisms.
- Construct the induced morphism of predeformation categories for a $1$-morphism.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Chapter *Artin's Axioms*, map [Tag 07XE](https://stacks.math.columbia.edu/tag/07XE) and Definition [Tag 07XF](https://stacks.math.columbia.edu/tag/07XF).
