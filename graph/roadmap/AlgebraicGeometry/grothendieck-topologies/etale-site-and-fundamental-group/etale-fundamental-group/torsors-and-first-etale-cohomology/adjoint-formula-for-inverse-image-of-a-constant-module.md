# Adjoint formula for inverse image of a constant module

Let $g\colon Y\to X$ be a morphism of schemes. For any set $A$, let $A_X,A_Y$ be its
constant sheaves on the small étale sites. Write $g^{-1}$ for inverse image and $g_*$ for
its right adjoint, direct image. The canonical comparison

$$
\varepsilon_A\colon g^{-1}A_X\xrightarrow{\sim}A_Y
$$

is natural in $A$. For $U$ étale over $X$, put $U_Y=U\times_X Y$ and let $p_U\colon U_Y\to U$
be the projection. Write $\mathrm{LC}(U,A)$ for locally constant functions on the underlying
space $|U|$ with values in $A$. The adjoint $A_X\to g_*A_Y$ is given on $U$ by

$$
\mathrm{LC}(U,A)\longrightarrow\mathrm{LC}(U_Y,A),\qquad s\longmapsto s\circ |p_U|.
$$

Fix a ring $R$, not necessarily commutative. For a left $R$-module $A$, use the same ring
on both sites and take the constant sheaves of left $R$-modules. The same formula gives
the adjoint of the canonical module isomorphism $\varepsilon_A$, naturally in $R$-linear
maps. In both cases the formula commutes with restriction in $U$.

More precisely, let $F$ forget the module structure and use subscripts $R$ and $\mathrm{Set}$
to distinguish the inverse images and comparisons. Identify $F(A_S)$ with the constant
sheaf of the underlying set on $S=X,Y$. The canonical map

$$
g^{-1}_{\mathrm{Set}}F(A_X)\longrightarrow F(g^{-1}_R A_X)
$$

adjoint to the underlying map of the module adjunction unit is an isomorphism. Following
it by $F(\varepsilon_{A,R})$ gives $\varepsilon_{A,\mathrm{Set}}$.

## Depends on

- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md): the identifications with locally constant functions for sets and modules.
- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md)
- [Constant Module](../../../etale-cohomology/etale-coefficient-categories/general-etale-coefficient-models/constant-module.md)
- [Adjunction](../../../etale-cohomology/etale-coefficient-categories/general-etale-pullback-coherence/adjunction.md): the inverse and direct images for left modules.

## Proof depends on

- [Disjoint constant families under étale base change](disjoint-constant-families-under-etale-base-change.md)
- [Inverse image of a representable étale sheaf](inverse-image-of-representable-etale-sheaves.md): the adjoint on test objects.
- [Const To Locally Constant Module](../const-to-locally-constant-module.md)
- [Locally Constant Module Sheaf Map](../locally-constant-module-sheaf-map.md)

## Expansion

- Identify the module adjunct by its values on constant sections and compare it with the set adjunct on the open fibers of a locally constant function.

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of the Stacks Project source repository:
  Section 59.36 (Tag 03PZ) (not read; unverified), Definition 59.36.1 (Tag 03Q0) (not read; unverified)
  and Lemma 59.36.2 (Tag 03Q1) (not read; unverified), for inverse image of sheaves of sets.
- For integer coefficients (`Scalar = ULift ℤ`), `constantSheafPullbackIso` in
  `MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality` gives the natural comparison
  of constant module sheaves. The formula on sections and its compatibility with forgetting
  the module structure are derived here.
