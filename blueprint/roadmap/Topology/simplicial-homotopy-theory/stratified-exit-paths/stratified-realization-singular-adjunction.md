# Stratified realization–singular adjunction

For a poset $P$ with its upper Alexandroff topology, stratified geometric realization is left adjoint to the exit-path simplicial set functor:

$$|-|_P\colon \mathrm{sSet}_{/N(P)}\ \rightleftarrows\ \mathrm{Top}_{/P}:\operatorname{Sing}_P.$$

For $k\colon K\to N(P)$ and $s\colon X\to P$, the adjunction identifies a simplicial map $K\to\operatorname{Sing}_P(X)$ over $N(P)$ with a continuous map $|K|\to X$ whose composite with $s$ is $\pi_P|k|$. This is an ordinary adjunction of slice categories; no assertion about localized model categories is needed.

## Depends on

- [Stratified geometric realization](stratified-geometric-realization.md)
- [Exit-path simplicial set](exit-path-simplicial-set.md)

## Proof

The defining pullback identifies a map over $N(P)$ with a map $K\to\operatorname{Sing}(X)$ whose image in $\operatorname{Sing}(P)$ is the composite of $k$ with the adjoint of $\pi_P$. Apply the ordinary realization–singular adjunction to that equation. The resulting equation is precisely the condition to be a map over $P$, naturally in both objects.

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, Recollection 1.2.6. The pullback proof uses the ordinary adjunction in topological spaces and does not need the enriched refinement of Remark 1.2.9.
- The mathlib Community, [*mathlib4*, `SingularSet.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SingularSet.lean), for the ordinary realization–singular adjunction `sSetTopAdj`.
