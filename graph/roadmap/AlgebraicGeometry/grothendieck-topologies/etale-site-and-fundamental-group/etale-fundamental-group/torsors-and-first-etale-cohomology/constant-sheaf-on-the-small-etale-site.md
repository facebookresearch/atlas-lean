# The constant sheaf on the small étale site

Let $X$ be a scheme and $M$ a set. For $U$ étale over $X$ let $\mathrm{LC}(U, M)$ be the set of
locally constant functions from the underlying topological space of $U$ to $M$.

1. $U \mapsto \mathrm{LC}(U, M)$ is a presheaf on the small étale site $X_{\mathrm{et}}$, isomorphic
   to the presheaf $U \mapsto \operatorname{Hom}_X(U, \underline{M}_X)$ represented by the constant
   scheme $\underline{M}_X = \coprod_{m \in M} X$, through the bijection of
   [Constant Hom Equiv](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes/constant-hom-equiv.md) on each
   $U$; it is a sheaf.
2. The constant sheaf of $M$ on $X_{\mathrm{et}}$, the sheafification of the constant presheaf, is
   isomorphic to this sheaf of locally constant functions, through the map that sends an element
   of $M$ to the constant function with that value.
3. The same holds for a ring $R$ and an $R$-module $M$: $U \mapsto \mathrm{LC}(U, M)$, with the
   pointwise module structure, is a sheaf of $R$-modules, and the constant sheaf of $R$-modules of
   $M$ is isomorphic to it, naturally in $M$: for an $R$-linear map $f \colon M \to M'$ the map of
   constant sheaves induced by $f$ corresponds to composition with $f$.

The map from the constant presheaf to $\mathrm{LC}(-, M)$ is locally surjective, through the
covering of $U$ by the open and closed fibres of a locally constant function, and locally injective,
the empty scheme being covered by the empty family.

## Depends on

- [Constant Hom Equiv](../../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/group-schemes/constant-hom-equiv.md), for
  morphisms to the constant scheme as locally constant functions
- [The small étale site is subcanonical](small-etale-site-is-subcanonical.md), for the sheaf
  represented by $\underline{M}_X$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Remark 59.23.2 (Tag 03P5): on the sites $(\mathit{Sch}/S)_\tau$ and $S_\tau$ the sheafification of
  the constant presheaf of a group $G$ has as sections over $U$ the Zariski locally constant maps
  $U \to G$, it is represented by the group scheme $G_S$, and by Lemma 59.15.8 (Tag 03O3) it is also
  the $\tau$-sheafification.
