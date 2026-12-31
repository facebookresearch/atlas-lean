# Mochizuki's Hom-theorem for smooth varieties over a sub-$p$-adic field

Let $p$ be a prime, let $k$ be a [sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md) with absolute Galois group $G_k$, let $X$ be a smooth
geometrically connected variety over $k$, and let $Y$ be a
[hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$, proper or not. Let $\Pi_X$ be the étale fundamental
group of $X$ and $\Pi_Y^{(p)}$ the
[geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md) of $Y$.

**Theorem (Mochizuki).** The [natural map](outer-homomorphism-of-a-dominant-morphism.md)

$$\Phi^{(p)}_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \xrightarrow{\;\sim\;} \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y^{(p)})$$

from the set of dominant $k$-morphisms $X \to Y$ to the set of continuous homomorphisms $\Pi_X \to \Pi_Y^{(p)}$ over $G_k$ with open
image, up to conjugation by elements of $\Delta_Y^{(p)}$, is bijective.

## Depends on

- [Sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md)
- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves

## Proof depends on

- [A dominant morphism to a hyperbolic curve is determined by its outer homomorphism](dominant-morphisms-determined-by-outer-homomorphisms.md), for uniqueness
- [Mochizuki's theorem for hyperbolic curves over a sub-$p$-adic field](mochizuki-theorem-for-curves-over-sub-p-adic-fields.md),
  the case of dimension one
- [Finitely generated extensions of sub-$p$-adic fields are sub-$p$-adic](finitely-generated-extensions-of-sub-p-adic-fields.md), for the rational
  function field $k(t)$

## Expansion

A good expansion starts by checking the statement against Theorem 16.5 of the source below. It then follows Section 16 there, checks each of the following steps against it, and
has pages for

- the reduction to a proper curve $Y$ and a surjective homomorphism, with the techniques of Theorem 14.1 and Corollary 14.2;
- a smooth projective model of $X$ and a pencil of hyperplane sections of it, with its generic member over $k(t)$ (Lemma 16.1);
- the surjectivity of the fundamental group of this member onto that of the model, a theorem of Lefschetz type, and, by purity, the surjectivity onto the fundamental group
  of the function field (Lemma 16.2);
- the induction on the dimension of $X$, which starts with curves;
- the extension of the morphism found on an open subset to $X$ (Lemma 16.3);
- the descent from $k(t)$ to $k$, by specialization of $t$ and linear disjointness.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Theorem 16.5, which is Theorem A (pp. 320–321)
  (not read; unverified).
