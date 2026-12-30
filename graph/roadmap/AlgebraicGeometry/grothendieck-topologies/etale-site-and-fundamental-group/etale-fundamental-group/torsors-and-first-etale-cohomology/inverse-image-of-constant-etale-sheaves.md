# Inverse image of a constant étale sheaf

Let $g\colon Y\to X$ be a morphism of schemes. For a set $A$, write $A_X$ and $A_Y$ for the
constant sheaves on the small étale sites of $X$ and $Y$. There is a canonical isomorphism

$$\varepsilon_A\colon g^{-1}A_X \xrightarrow{\sim} A_Y,$$

natural in $A$. For each $U$ étale over $X$, its adjoint $A_X\to g_*A_Y$ sends a locally
constant function $U\to A$ to its composite with the projection $U\times_X Y\to U$ on
underlying spaces.

For a ring $R$ and a left $R$-module $A$, the same formula gives an isomorphism of sheaves of
left $R$-modules, natural in $R$-linear maps.

## Expansion

- Preservation of disjoint unions of schemes by base change.
- Compatibility of inverse image with forgetting the module structure of a sheaf.

## Depends on

- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md)
- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md)

## Proof depends on

- [Inverse image of a representable étale sheaf](inverse-image-of-representable-etale-sheaves.md)

## Sources

The isomorphism for constant sheaves is derived here. The Stacks Project reference specifies the
inverse image functor for sheaves of sets.

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of the Stacks Project source repository:
  Section 59.36 (Tag 03PZ), inverse image, with Definition 59.36.1 (Tag 03Q0) and Lemma 59.36.2
  (Tag 03Q1).

For integer coefficients (`Scalar = ULift ℤ`), `constantSheafPullbackIso` in
`MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality` gives the natural isomorphism of
constant sheaves under inverse image.
