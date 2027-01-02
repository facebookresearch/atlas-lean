# Backward ancestral walks in the torus Moran model

In the neutral Moran stepping-stone model on the torus, take any nonempty sample of distinct slots at a fixed time $t\in\mathbb R$. Trace each slot through its successive parental choices, indexing the paths by backward time $s\ge 0$, corresponding to clock time $t-s$. The resulting paths are coalescing continuous-time walks on the slots: each distinct current ancestral slot follows the model's rate-one parental transition rule independently until a transition takes it to another current ancestral slot, at which point the two paths merge and thereafter follow one path. In particular, the colony coordinate of a single path is a continuous-time random walk with jump rate $\nu$ and displacement law $q_L$; different slots in the same colony do not by that fact alone represent the same ancestor.

## Depends on

- [Neutral Moran stepping-stone model on a two-dimensional torus](torus-moran-stepping-stone.md)

## Proof depends on

None.

## Sources

- I. Zähle, J. T. Cox and R. Durrett, The stepping stone model. II: Genealogies and the infinite sites model, Annals of Applied Probability 15 (2005), 671–699, doi:10.1214/105051604000000701, Section 1, p. 672, and Section 3, p. 683.
