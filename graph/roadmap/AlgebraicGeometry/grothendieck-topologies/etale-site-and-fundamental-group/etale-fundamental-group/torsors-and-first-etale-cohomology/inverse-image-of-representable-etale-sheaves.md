# Inverse image of a representable étale sheaf

Let $g\colon Y\to X$ be a morphism of schemes and let $V\to X$ be étale. Write $h_V$ for the
sheaf of sets $U\mapsto\operatorname{Hom}_X(U,V)$ on the small étale site of $X$, and use the
same notation over $Y$. There is a canonical isomorphism of sheaves on $Y_{\mathrm{et}}$

$$g^{-1}h_V \cong h_{V\times_X Y}.$$

Its adjoint $h_V\to g_*h_{V\times_X Y}$ sends an $X$-morphism $U\to V$ to its base change
$U\times_X Y\to V\times_X Y$.

## Depends on

- [The small étale site is subcanonical](../../the-tale-topologies-are-subcanonical/small-etale-site-subcanonical.md)
- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md), for $g^{-1}$ and $g_*$

## Proof depends on

- [Sheafified left Kan extension is left adjoint to restriction](sheafified-left-kan-extension-adjunction.md)
- [Yoneda lemma, covariant form](../../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/yoneda-lemma.md), applied to the opposite of each small site: sheaves form a full subcategory of presheaves and the representables are sheaves.
- [Uniqueness of representing objects](../../../../../CategoryTheory/categories-and-functors/yoneda-lemma-and-representable-functors/uniqueness-of-representing-objects.md), applied in the opposite of the category of sheaves on $Y_{\mathrm{et}}$ to evaluation at $V\times_X Y$.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of the Stacks Project source repository:
  Section 59.36 (Tag 03PZ), inverse image, with Definition 59.36.1 (Tag 03Q0) and Lemma 59.36.2
  (Tag 03Q1).

Lemma 59.36.2(4) gives the isomorphism of sheaves. The description of its adjoint by base
change of test maps is derived here.
