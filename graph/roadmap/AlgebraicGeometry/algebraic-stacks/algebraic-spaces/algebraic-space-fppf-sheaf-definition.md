# Algebraic space as an fppf sheaf with étale presentation

An algebraic space over a base scheme $S$ is intrinsically defined (without fixing a presentation) as a sheaf of sets $F$ on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ whose diagonal $F \to F \times F$ is representable by schemes and which admits a surjective étale morphism $U \to F$ from a scheme $U$.

Let $S$ be a scheme contained in a big fppf site $\mathrm{Sch}_{\mathrm{fppf}}$. Unlike a presentation-carrying model specifying a fixed étale equivalence relation, the intrinsic sheaf-theoretic notion asks only for the existence of an étale cover.

**Definition (Algebraic space).** An **algebraic space over $S$** is a presheaf of sets

$$F \colon (\mathrm{Sch}/S)_{\mathrm{fppf}}^{\mathrm{op}} \longrightarrow \mathrm{Set}$$

satisfying the following three conditions:

1. (**Sheaf condition**) $F$ is a sheaf for the fppf topology on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$;
2. (**Representable diagonal**) the diagonal transformation $\Delta \colon F \to F \times F$ is representable by schemes: for every scheme $T \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ and every morphism $T \to F \times F$, the fiber product $T \times_{F \times F} F$ is representable by a scheme; and
3. (**Existence of an étale atlas**) there exists a scheme $U \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ and a transformation $h_U \to F$ that is surjective and étale (every representable base change $U \times_F T \to T$ along a scheme $T \to F$ is surjective and étale).

Every scheme $T$ over $S$ defines an algebraic space via its functor of points $h_T$ (`Tag 025Z`), because the fppf topology is subcanonical, the diagonal $T \to T \times_S T$ is a morphism of schemes, and $\mathrm{id}_T \colon T \to T$ is surjective and étale.

## Depends on

- [Universal effective epimorphisms for fpqc coverings](../flat-descent/fpqc-universal-effective-epimorphisms.md)
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Algebraic Space Over](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md)

## Proof depends on

- [Universal effective epimorphisms for fpqc coverings](../flat-descent/fpqc-universal-effective-epimorphisms.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Algebraic Space Over](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)) and Lemma ([Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, Definition 1.1.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Definition 5.1.10.
