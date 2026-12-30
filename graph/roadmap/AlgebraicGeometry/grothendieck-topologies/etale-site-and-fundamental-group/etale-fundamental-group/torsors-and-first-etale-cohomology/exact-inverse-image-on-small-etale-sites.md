# The exact inverse image on small étale sites

Let $g \colon Y \to X$ be a morphism of schemes. Write $u \colon X_{\mathrm{et}} \to Y_{\mathrm{et}}$
for base change $U \mapsto U \times_X Y$ on the small étale sites. Use sheaves of sets, or
sheaves of left $R$-modules for a ring $R$. For a sheaf $G$ on $Y_{\mathrm{et}}$, its direct
image on $X_{\mathrm{et}}$ is given by $(g_*G)(U)=G(u(U))$ for each $U$ étale over $X$.

For a sheaf $F$ on $X_{\mathrm{et}}$, let $g^{-1}F$ be the sheafification of the following
presheaf on schemes $V$ étale over $Y$:

$$V \longmapsto \varinjlim_{(U,a\colon V\to u(U))} F(U).$$

An arrow from $(U,a)$ to $(U',a')$ is a map $b\colon U'\to U$ over $X$ with
$u(b)\circ a'=a$; the transition map is restriction along $b$. The colimit is taken in sets or
in left $R$-modules, respectively. This presheaf is the left Kan extension along $u^{\mathrm{op}}$.

The functor $g^{-1}$ is left adjoint to $g_*$. On sheaves of $R$-modules it is exact: it takes
every short exact sequence of sheaves to a short exact sequence.

## Expansion

- Left exactness of sheafification of presheaves of left $R$-modules.

## Depends on

- [Étale base change](../../../../derived-algebraic-geometry/moduli-of-objects/classical-stacks-of-complexes-and-comparison/classical-complexes-source-models/etale-base-change.md)
- [Sheaves of modules on the small étale site](../../../etale-cohomology/etale-coefficient-categories/general-etale-coefficient-models/coefficient-sheaves.md)
- [Pointwise left Kan extensions](../../../../../CategoryTheory/adjunctions-and-kan-extensions/kan-extensions-and-dense-functors/pointwise-left-kan-extensions/statement.md)
- [The abelian structure on a category of sheaves](../../../../../CategoryTheory/sites-and-sheaves/sheafification-and-limits-of-sheaves/the-abelian-structure-on-a-category-of-sheaves/statement.md)

## Proof depends on

- [Pointwise colimit formula for left Kan extension](../../../l-adic-cohomology/pro-etale-cohomology-functoriality/lan-evaluation.md)
- [Sheafified left Kan extension is left adjoint to restriction](sheafified-left-kan-extension-adjunction.md)
- [Preservation of finite limits by left Kan extension along a representably flat functor](../../../l-adic-cohomology/pro-etale-cohomology-functoriality/flat-lan-exact.md)

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of the Stacks Project source repository:
  Section 59.36 (Tag 03PZ), inverse image, with Definition 59.36.1 (Tag 03Q0) and Lemma 59.36.2
  (Tag 03Q1).

The Stacks Project reference covers sheaves of sets and of abelian groups. The adjunction and
exactness for sheaves of left $R$-modules over an arbitrary ring $R$ are derived here.

In `MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality`, `baseChange_isContinuous` and
`baseChange_preservesFiniteLimits` give the two prerequisites on $u$: continuity for the small
étale topologies and preservation of finite limits. For integer coefficients (`Scalar = ULift ℤ`),
`pullback` and `pullbackAdjunction` give the inverse image and its adjunction, and
`pullbackFiniteLimits` and `pullbackFiniteColimits` give preservation of finite limits and
finite colimits.
