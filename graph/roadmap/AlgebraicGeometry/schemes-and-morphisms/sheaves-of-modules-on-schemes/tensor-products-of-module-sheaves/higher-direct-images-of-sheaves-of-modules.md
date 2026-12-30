# Higher direct images of sheaves of modules on ringed spaces

Let $f:X'\to X$ be a [morphism of ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md). The category $\operatorname{Mod}(\mathcal O_{X'})$ of sheaves of $\mathcal O_{X'}$-modules is abelian, and every object of it embeds into an injective one. The direct image

$$
f_*:\operatorname{Mod}(\mathcal O_{X'})\to\operatorname{Mod}(\mathcal O_X)
$$

is an additive and left exact functor. For $q\ge0$ the *$q$-th higher direct image* $R^qf_*$ is its $q$-th [right derived functor](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md). So for an injective resolution $0\to\mathcal F\to\mathcal I^0\to\mathcal I^1\to\cdots$ in $\operatorname{Mod}(\mathcal O_{X'})$

$$
R^qf_*\mathcal F=H^q(f_*\mathcal I^0\to f_*\mathcal I^1\to\cdots),
$$

and $R^0f_*\mathcal F\cong f_*\mathcal F$.

## Depends on

- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md), for morphisms of ringed spaces and the direct image
- [Right derived functors from injective resolutions](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)

## Proof depends on

- [The abelian structure on a category of sheaves](../../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md), for the kernels and cokernels
- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md), item 1, for the left exactness of $f_*$
- [Grothendieck abelian categories have enough injectives](../../../../CategoryTheory/additive-and-abelian-categories/grothendieck-categories-and-embedding-theorems/grothendieck-abelian-categories-have-enough-inje/statement.md), for modules over a ring
- [Exactness of a complex of sheaves can be read off on stalks](../../../../Topology/sheaves-on-spaces/sheaves-of-abelian-groups-and-stalkwise-exactnes/exactness-of-a-complex-of-sheaves-can-be-read-of.md)
- [The skyscraper sheaf at a point](../../../../Topology/sheaves-on-spaces/skyscraper-sheaves/the-skyscraper-sheaf-at-a-point.md), for the injective sheaves

## Expansion

- Source check: compare with the source below, where the higher direct images are first defined for sheaves of abelian groups.
- A good expansion gives a page to the description of $R^qf_*\mathcal F$ as the sheaf associated with $V\mapsto H^q(f^{-1}(V),\mathcal F)$.

## Sources

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter III, Proposition 2.2, for the injective sheaves of modules, and Chapter III, Section 8, for the higher direct images.
