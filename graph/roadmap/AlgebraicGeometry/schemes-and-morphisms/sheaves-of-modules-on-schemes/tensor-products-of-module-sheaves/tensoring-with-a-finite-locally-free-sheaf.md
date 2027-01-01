# Tensoring with a finite locally free sheaf is exact and preserves injective sheaves of modules

Let $X$ be a ringed space and let $\mathcal E$ be a [locally free sheaf of finite rank](tensor-product-and-inverse-image-on-ringed-spaces.md) on $X$. Let $\mathcal E^\vee$ be the dual sheaf, whose sections over an open set $U$ are the homomorphisms $\mathcal E|_U\to\mathcal O_U$. It is locally free of finite rank as well.

1. The functor $-\otimes\mathcal E:\operatorname{Mod}(\mathcal O_X)\to\operatorname{Mod}(\mathcal O_X)$ is exact.
2. The functor $-\otimes\mathcal E^\vee$ is left adjoint to $-\otimes\mathcal E$: there are isomorphisms

    $$
    \operatorname{Hom}(\mathcal G\otimes\mathcal E^\vee,\mathcal F)\cong\operatorname{Hom}(\mathcal G,\mathcal F\otimes\mathcal E),
    $$

    which are natural in $\mathcal F$ and $\mathcal G$.
3. If $\mathcal I$ is an injective object of $\operatorname{Mod}(\mathcal O_X)$, then so is $\mathcal I\otimes\mathcal E$.

## Depends on

- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md)

## Proof depends on

- [Tensor product and inverse image of sheaves of modules on ringed spaces](tensor-product-and-inverse-image-on-ringed-spaces.md), items 2 and 3
- [Exactness of a complex of sheaves can be read off on stalks](../../../../Topology/sheaves-on-spaces/sheaves-of-abelian-groups-and-stalkwise-exactnes/exactness-of-a-complex-of-sheaves-can-be-read-of.md), for item 1

## Expansion

- Source check: compare with the two places in the source below.

## Sources

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977, Chapter II, Exercise 5.1, for the dual of a locally free sheaf of finite rank, and Chapter III, Lemma 6.6, for item 3.
