# Projectivity and projective linear group

A projectivity between projective spaces over a field $K$ is a bijection induced by a $K$-linear isomorphism of the underlying vector spaces. The projectivities from $\mathbb{P}(V)$ to itself form the projective linear group $\mathrm{PGL}(V) = \mathrm{GL}(V) / K^\times \mathrm{Id}_V$.

Let $K$ be a field and let $V, W$ be $K$-vector spaces of dimension at least $1$. Every $K$-linear isomorphism $f : V \to W$ sends $1$-dimensional subspaces to $1$-dimensional subspaces and therefore defines a bijection $\mathbb{P}(f) : \mathbb{P}(V) \to \mathbb{P}(W)$ by $\mathbb{P}(f)(K v) = K f(v)$; such a map is called a **projectivity** (or projective isomorphism).

Two linear isomorphisms $f, g : V \to W$ induce the same projectivity $\mathbb{P}(f) = \mathbb{P}(g)$ if and only if $g = \lambda f$ for some scalar $\lambda \in K^\times$. In particular, the kernel of the homomorphism $\mathrm{GL}(V) \to \mathrm{Sym}(\mathbb{P}(V))$ is the subgroup $K^\times \mathrm{Id}_V$ of nonzero scalar homotheties, and its image is canonically isomorphic to $\mathrm{PGL}(V) = \mathrm{GL}(V) / K^\times \mathrm{Id}_V$.

## Depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Proof depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Sources

- M. Berger, [*Geometry I*](https://doi.org/10.1007/978-3-540-93815-6), Springer, 1987, §4.5, pp. 115–117.
- P. Samuel, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-3896-6), Springer, 1988, Ch. I, §7, pp. 17–19.
