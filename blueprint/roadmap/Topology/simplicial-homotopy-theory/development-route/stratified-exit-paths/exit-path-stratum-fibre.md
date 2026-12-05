# Fibres of the exit-path simplicial set

Let $X\to P$ be any poset-stratified topological space. For every label $p\in P$, the strict simplicial fibre $\operatorname{Sing}_P(X)\times_{N(P)}\Delta^0$, where the chosen vertex of $N(P)$ is $p$, is naturally isomorphic to $\operatorname{Sing}(X_p)$. This fibre is a Kan complex even if $X\to P$ is not conical.

## Depends on

- [Exit-path simplicial set](exit-path-simplicial-set.md)
- [Kan complex](../../kan-complex.md)

## Proof

In the fibre the chain of labels is constant at $p$. A simplex there is therefore a continuous map with image in $X_p$, equivalently a continuous map to the subspace $X_p$. The identification commutes with every face and degeneracy. To see the Kan property, any map from a realized horn into $X_p$ extends by a retraction from the topological simplex onto that horn: for the horn opposite the $i$-th face, subtract $d=\min_{j\ne i}t_j$ from each coordinate $t_j$ with $j\ne i$ and add $nd$ to $t_i$. At least one of the other coordinates becomes zero, and points already on the horn are fixed.

## Sources

- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Annales scientifiques de l'École normale supérieure 57 (2024), 351–384, §1.2.7.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Remark A.6.3 and the opening of the proof of Theorem A.6.4.
