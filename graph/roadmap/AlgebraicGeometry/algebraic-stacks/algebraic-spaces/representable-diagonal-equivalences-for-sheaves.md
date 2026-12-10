# Characterizations of representable diagonals for sheaves on schemes

For a presheaf $F$ on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$, the diagonal $\Delta \colon F \to F \times F$ is representable by schemes if and only if every morphism $h_U \to F$ from a scheme is representable, equivalently every fiber product $h_U \times_F h_V$ of schemes over $F$ is representable by a scheme.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $F$ be a presheaf of sets on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

**Lemma.** The following conditions on $F$ are equivalent:

1. the diagonal transformation $\Delta \colon F \to F \times F$ is representable by schemes;
2. for every scheme $U \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ and every section $a \in F(U)$, the associated transformation $a \colon h_U \to F$ is representable by schemes; and
3. for every pair of schemes $U, V \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ and any sections $a \in F(U)$ and $b \in F(V)$, the fiber product $h_U \times_{a, F, b} h_V$ is representable by a scheme.

Moreover, if $H$ is an fppf sheaf whose diagonal $\Delta_H \colon H \to H \times H$ is representable by schemes, and $F \to H$, $G \to H$ are morphisms from algebraic spaces over $S$, then the fiber product $F \times_H G$ is an algebraic space over $S$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 025W](https://stacks.math.columbia.edu/tag/025W)) and Lemma ([Tag 04T9](https://stacks.math.columbia.edu/tag/04T9)).
