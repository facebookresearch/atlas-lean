# Pullback of étale cohomology along a morphism of schemes

Let $g\colon Y\to X$ be a morphism of schemes and $R$ a ring. On sheaves of left $R$-modules
on the small étale sites, $g^{-1}$ is the exact left adjoint to $g_*$. It is given by
sheafifying the left Kan extension along the opposite of $U\mapsto U\times_X Y$. For every
left $R$-module $A$, write $\varepsilon_A\colon g^{-1}A_X\xrightarrow{\sim}A_Y$ for the canonical
comparison of constant sheaves.

For $S=X,Y$ write $H^n(S_{\mathrm{et}},M)=\operatorname{Ext}^n_S(R_S,M)$, with Ext taken in
sheaves of left $R$-modules on $S_{\mathrm{et}}$. Given such sheaves $F$ on $X_{\mathrm{et}}$ and
$G$ on $Y_{\mathrm{et}}$ and a map $c\colon g^{-1}F\to G$, the pullback for each integer $n\ge 0$ is

$$g_c^*\colon H^n(X_{\mathrm{et}},F)\longrightarrow H^n(Y_{\mathrm{et}},G),\qquad
  x\longmapsto c\circ T_g(x)\circ\varepsilon_R^{-1}.$$

Here $T_g$ is transport of Ext classes by $g^{-1}$, and composition is the Yoneda product,
with ordinary morphisms in degree zero. Taking $G=g^{-1}F$ and $c$ the identity gives the
pullback $g^*$ with values in $H^n(Y_{\mathrm{et}},g^{-1}F)$.

For coefficient maps $f\colon F'\to F$ on $X_{\mathrm{et}}$ and $d\colon G\to G'$ on
$Y_{\mathrm{et}}$, write $f_*$ and $d_*$ for postcomposition on cohomology. Then

$$g^*_{c\circ g^{-1}f}=g_c^*\circ f_*,\qquad
  g^*_{d\circ c}=d_*\circ g_c^*.$$

## Expansion

- Associativity of the Yoneda product.
- Compatibility of transport by an exact functor $T$ with degree-zero classes: $T([f])=[T(f)]$
  for every morphism $f$.

## Depends on

- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md)
- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md)
- [Adjoint formula for inverse image of a constant module](adjoint-formula-for-inverse-image-of-a-constant-module.md), for $\varepsilon_A$
- [Ext by shifted morphisms](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/ext-by-shifted-morphisms/statement.md)
- [Transport of Ext classes by exact functors](../../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/transport-of-ext-classes-by-exact-functors/statement.md), for $T_g$

## Proof depends on

- [Exact functors preserve Yoneda products](exact-functors-preserve-yoneda-products.md)

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Section 59.36 (Tag 03PZ), inverse image, with Definition 59.36.1 (Tag 03Q0) and Lemma 59.36.2
  (Tag 03Q1).

The Stacks Project reference concerns inverse image for sheaves of sets and of abelian groups.
The coefficient identities for arbitrary $R$ are derived here. For the conventions on composition
and degree zero,
see Mathlib, `CategoryTheory.Abelian.Ext.comp` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean:127`)
and `CategoryTheory.Abelian.Ext.mk₀` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean:181`).

For integer coefficients (`Scalar = ULift ℤ`), `MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality`
gives the [pullback formula](../cohomology-pullback-apply.md) and the two identities, respectively
[`cohomologyPullback_comp_mk₀`](../cohomology-pullback-comp-mk.md) and
[`cohomologyPullback_comp`](../cohomology-pullback-comp.md).
