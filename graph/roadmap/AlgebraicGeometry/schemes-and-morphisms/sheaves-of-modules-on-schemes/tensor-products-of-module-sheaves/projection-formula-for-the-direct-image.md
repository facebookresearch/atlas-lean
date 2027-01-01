# Projection formula for the direct image and a finite locally free sheaf

Let $f:X'\to X$ be a [morphism of ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md), $\mathcal F$ a sheaf of $\mathcal O_{X'}$-modules and $\mathcal E$ a sheaf of $\mathcal O_X$-modules. The *projection map*

$$
\pi_{\mathcal F,\mathcal E}:\ f_*\mathcal F\otimes\mathcal E\longrightarrow f_*(\mathcal F\otimes f^*\mathcal E)
$$

is the homomorphism that corresponds, by the adjunction of $f^*$ and $f_*$, to the composite

$$
f^*(f_*\mathcal F\otimes\mathcal E)\cong f^*f_*\mathcal F\otimes f^*\mathcal E\longrightarrow\mathcal F\otimes f^*\mathcal E,
$$

where the second map is the tensor product of the counit $f^*f_*\mathcal F\to\mathcal F$ and the identity. It is natural in $\mathcal F$ and in $\mathcal E$.

If $\mathcal E$ is locally free of finite rank, then $\pi_{\mathcal F,\mathcal E}$ is an isomorphism for every $\mathcal F$.

## Depends on

- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md)

## Proof depends on

- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md), items 1 to 3 and 5

## Expansion

- Source check: compare with the source below.

## Related topics

- [Projection Formula Map](normalized-module-tensor-maps/projection-formula-map.md): the natural map for sheaves of modules on schemes

## Sources

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter II, Exercise 5.1 (d).
