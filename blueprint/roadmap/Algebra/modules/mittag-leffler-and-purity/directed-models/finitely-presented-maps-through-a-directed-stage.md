# Finitely presented maps through a directed stage

Let $R$ be a commutative unital ring, $P$ a finitely presented $R$-module,
and $(M_i,u_{ij})$ a small nonempty directed system of $R$-modules.
The canonical comparison
$$
\operatorname{colim}_i\operatorname{Hom}_R(P,M_i)
\longrightarrow \operatorname{Hom}_R(P,\operatorname{colim}_iM_i)
$$
is bijective. In particular, every map from $P$ to the colimit factors
through a stage, and two stage maps from $P$ whose composites to the
colimit agree become equal after transition to a common later stage.

## Proof sketch

Choose a finite free presentation of $P$. Represent the images of the
finitely many generators at a common stage. Each of the finitely many
relations then has zero image in the colimit. Move to a common later stage
where all the relations vanish, so the map descends to $P$ there.
For injectivity, move the two representatives to a common stage and use
eventual equality on each of the finitely many generators, then take one
stage above all the resulting witnesses. Empty generator or relation lists
cause no problem because the index is nonempty.

## Sources

- [The Stacks Project, Algebra, finitely presented Hom and directed colimits](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1658-L1687)

## Depends on

- [Directed systems of ordinary modules](directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](direct-sum-quotient-model-for-module-colimits.md)
- [Kernel presentation agrees with finite free presentation over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Common stage witnesses for module colimits](common-stage-witnesses-for-module-colimits.md)
- [A finite presentation gives a finite free right-exact ladder](../../finite-presentations-and-tensor-products/finite-presentation-right-exact-free-ladder.md)
