# Grothendieck's Hom- and Isom-conjectures over sub-$p$-adic fields

Let $k$ be a field that is [sub-$p$-adic](embedding-witnesses-for-sub-p-adic-fields.md) for some prime $p$, for instance
[a number field](a-finite-local-witness-for-every-number-field.md), a [finitely generated extension of $\mathbb{Q}$](finitely-generated-extensions-of-sub-p-adic-fields.md)
or a [finite extension of $\mathbb{Q}_p$](a-finite-local-witness-for-every-number-field.md). Write $\Pi_X$ for the étale fundamental group of a geometrically
connected variety $X$ over $k$, and $\Delta_X$ for that of $X_{\bar k}$.

**Theorem (Mochizuki).**

1. (Hom-conjecture.) Let $X$ be a smooth geometrically connected variety over $k$ and $Y$ a
   [hyperbolic curve](../hyperbolic-curves-and-isomorphism-conjecture.md) over $k$, proper or not. The
   [natural map](outer-homomorphism-of-a-dominant-morphism.md)

    $$\Phi_{X,Y} \colon \operatorname{Hom}_k^{\mathrm{dom}}(X, Y) \to \operatorname{Hom}^{\mathrm{open,out}}_{G_k}(\Pi_X, \Pi_Y)$$

   is bijective.

2. (Isom-conjecture.) Let $X$ and $Y$ be hyperbolic curves over $k$, proper or not. The natural map

    $$\operatorname{Isom}_k(X, Y) \to \operatorname{Isom}^{\mathrm{out}}_{G_k}(\Pi_X, \Pi_Y)$$

   to the set of isomorphisms of topological groups $\Pi_X \to \Pi_Y$ over $G_k$, up to conjugation by elements of $\Delta_Y$, is
   bijective.

## Depends on

- [Sub-$p$-adic field](embedding-witnesses-for-sub-p-adic-fields.md)
- [The open outer homomorphism of a dominant morphism to a hyperbolic curve](outer-homomorphism-of-a-dominant-morphism.md)
- [Hyperbolic curves and Grothendieck's anabelian Hom/Isom conjecture](../hyperbolic-curves-and-isomorphism-conjecture.md), for hyperbolic curves and the two conjectures

## Proof depends on

- [A finite local witness for every number field](a-finite-local-witness-for-every-number-field.md), for the number field and finite local field examples
- [Finitely generated extensions of sub-$p$-adic fields are sub-$p$-adic](finitely-generated-extensions-of-sub-p-adic-fields.md), for the example over $\mathbb{Q}$
- [Mochizuki's Hom-theorem for smooth varieties over a sub-$p$-adic field](hom-theorem-for-smooth-varieties.md),
  applied to $\Pi_X \to \Pi_Y \to \Pi_Y^{(p)}$ and to the coverings of $X$ and $Y$ that correspond to each open normal subgroup of
  $\Pi_Y$; these are again a smooth variety and a hyperbolic curve over a finite extension of $k$
- [A dominant morphism to a hyperbolic curve is determined by its outer homomorphism](dominant-morphisms-determined-by-outer-homomorphisms.md),
  for the compatibility of the resulting morphisms between the coverings, which gives a morphism $X \to Y$ that induces the given
  homomorphism to $\Pi_Y$ itself, and, for 2, for the fact that the morphisms given by an isomorphism and by its inverse are inverse to
  each other

## Expansion

A good expansion starts by checking both parts against the two remarks of the source given below, for the full fundamental group of the target and for
proper and affine curves. It then has pages for

- the passage from the geometrically pro-$p$ quotients of all coverings of $Y$ to the full group $\Pi_Y$;
- the deduction of the Isom-conjecture from the Hom-conjecture.

## Sources

- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Remark after Theorem 16.5, for the full fundamental group, and
  remark (3) after Theorem A (pp. 320–321), for the Isom-conjecture (not read; unverified).
