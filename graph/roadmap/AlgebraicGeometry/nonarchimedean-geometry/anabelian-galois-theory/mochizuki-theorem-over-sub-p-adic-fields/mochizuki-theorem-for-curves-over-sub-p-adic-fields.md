# Mochizuki's theorem for hyperbolic curves over a sub-$p$-adic field

Let $p$ be a prime, let $k$ be a [sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md), and let $X$ and $Y$ be
[hyperbolic curves](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$, proper or not.

**Theorem (Mochizuki).** The [natural map](outer-homomorphism-of-a-dominant-morphism.md)

$$\Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)})$$

is bijective.

## Expansion

A good expansion starts by checking the statement against Corollaries 15.3 and 15.5 of the source below. It then passes from finite extensions of $\mathbb{Q}_p$ to all
sub-$p$-adic fields as in Section 15 there, checks each of the following steps against it, and states and links:

- for $k$ finitely generated over $\mathbb{Q}_p$, an induction on the transcendence degree of $k$ over $\mathbb{Q}_p$, in which $k$ is the function field of a curve over a field
  $K$ of smaller transcendence degree and $X$ and $Y$ are the generic fibres of families of curves over that curve;
- the homomorphism that $\varphi$ gives between the fundamental groups of the fibres over a $K$-point of the base, built from the completed local ring at that point and a
  disc, with its surjectivity (Lemma 15.1);
- the fact that the homomorphism given by the generic point of the curve over the base field itself factors through the fundamental group of the proper curve (Lemma 15.2),
  which is not a formality;
- the scheme over the base that parametrizes the morphisms between the fibres, which is finite and unramified, and finite étale over a dense open subset, and the Galois
  descent that gives a morphism over $k$ (Corollary 15.3);
- for a sub-$p$-adic field $k$, the descent of the morphism from a field finitely generated over $\mathbb{Q}_p$ to a finite Galois extension of $k$, since morphisms between
  hyperbolic curves have no moduli, and then to $k$ by equivariance, for which the source uses that the absolute Galois group of $k$ has trivial centre (Lemmas 15.6 to 15.8,
  Corollary 15.5 and the remark after it).

## Depends on

- [Sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md)
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves

## Proof depends on

- [Mochizuki's theorem for hyperbolic curves over a finite extension of $\mathbb{Q}_p$](mochizuki-theorem-over-p-adic-local-fields.md)
- [A dominant morphism to a hyperbolic curve is determined by its outer homomorphism](dominant-morphisms-determined-by-outer-homomorphisms.md)
- [Open subgroups of the pro-$p$ fundamental group of a hyperbolic curve have trivial centralizer](trivial-centralizers-in-pro-p-curve-groups.md)
- [Finitely generated extensions of sub-$p$-adic fields are sub-$p$-adic](finitely-generated-extensions-of-sub-p-adic-fields.md)

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Corollary 15.3, for fields finitely generated over $\mathbb{Q}_p$, and Corollary 15.5, for sub-$p$-adic fields (not read; unverified).
