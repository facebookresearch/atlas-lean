# Classifying stack of a group algebraic space and fppf torsors

For a group algebraic space $G$ over an algebraic space $B$ acting trivially on $B$, the classifying stack $BG = [B/G]$ is canonically equivalent to the stack of fppf $G$-torsors, and when $G \to B$ is flat and locally of finite presentation, also to the stack of principal homogeneous $G$-spaces.

Let $S$ be a scheme, let $B$ be an algebraic space over $S$, and let $G$ be a group algebraic space over $B$ acting trivially on $B$. The **classifying stack** of $G$ over $B$ is the quotient stack $BG := [B/G]$ over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$. Recall (`Tag 04TY`) that a **principal homogeneous $G_U$-space** over a $B$-scheme $U$ is a pseudo $G_U$-torsor $P \to U$ (an algebraic space with a $G_U$-action such that $G_U \times_U P \to P \times_U P$ is an isomorphism) that admits a section after base change along some **fpqc** covering $\{U_i \to U\}_{i \in I}$.

**Theorem (Torsor description of $BG$).**

1. The stacks in groupoids $[B/G]$, $[[B/G]]$, and $G\text{-}\mathrm{Torsors}$ (the stack whose fiber over $U \to B$ is the groupoid of fppf $G_U$-torsors over $U$) are canonically equivalent over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.
2. If $G \to B$ is flat and locally of finite presentation, then every principal homogeneous $G_U$-space $P \to U$ is automatically flat and locally of finite presentation over $U$ (by fpqc descent of those properties) and hence trivializes over the fppf covering $P \to U$ itself, so $BG$ is also canonically equivalent to the stack $G\text{-}\mathrm{Principal}$ of principal homogeneous $G$-spaces.

In particular, the canonical morphism $B \to BG$ classifies the trivial $G$-torsor, and its $2$-fiber product along a morphism $U \to BG$ classifying a $G_U$-torsor $P \to U$ recovers $P \to U$.

## Depends on

- [Equivalence of the group quotient stack with the stack of equivariant torsors](group-quotient-stack-and-torsor-description.md)
- [Algebraic Space Over](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md)
- [Torsor](../../group-schemes/torsors-and-quotients/group-torsor-geometry/torsor.md)

## Proof depends on

- [Equivalence of the group quotient stack with the stack of equivariant torsors](group-quotient-stack-and-torsor-description.md)
- [Torsor](../../group-schemes/torsors-and-quotients/group-torsor-geometry/torsor.md)
- [The fppf topology on schemes](../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 04TY](https://stacks.math.columbia.edu/tag/04TY)) and Lemma ([Tag 0CQJ](https://stacks.math.columbia.edu/tag/0CQJ)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §8.1.12 and Ch. 12.
