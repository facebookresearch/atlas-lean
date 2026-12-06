# Path families over a fixed exit edge

Let $X\to P$ be poset-stratified and $a\leq b$ in $P$. The $m$-simplices of $D_X(a\leq b)$ are naturally the continuous maps $|\Delta^m|\times[0,1]\to X$ sending $|\Delta^m|\times\{0\}$ into $X_a$ and $|\Delta^m|\times(0,1]$ into $X_b$. The simplicial operators precompose on $|\Delta^m|$. The initial-vertex map to $\operatorname{Sing}(X_a)$ evaluates the family at time $0$.

## Depends on

- [Fixed-chain exit simplex space](fixed-chain-space.md)
- [Stratified realization–singular adjunction](../stratified-realization-singular-adjunction.md)

## Proof

A simplex in the fibre is a map over $N(P)$ from $\Delta^1\times\Delta^m$, with the label supplied by the first projection. The stratified realization adjunction converts it to a map to $X$ whose label is fixed on the realized domain. The canonical realization product homeomorphism for these finite simplices identifies the first projection with the interval coordinate. By the last-supported-vertex rule, the label is $a$ at zero and $b$ at every positive time, also when $a=b$. Naturality of the product comparison gives the asserted simplicial operators.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, §§A.6–A.7, the edge case following Example A.7.5 and the fixed-length objects in the proof of Lemma A.7.7.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, Recollection 1.2.6 and Remark 1.2.9, for the stratified simplex realization and parameter formula. Here the domains are finite polyhedra with their ordinary topology.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, §§1.2.6–1.2.9, applied to the given one-simplex of the label nerve. Realizations of the finite parameter simplices have their ordinary topology, and the last-vertex label gives exactly the two time conditions in the statement.
