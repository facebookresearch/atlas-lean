# Averages of coordinate products on the unit sphere

Let $n\ge1$, let $S^{n-1}=\{\omega\in\mathbb R^n:|\omega|=1\}$, and write $\sigma$ for its surface measure. For any two coordinate indices $i,j\in\{1,\ldots,n\}$,

$$
\frac{1}{\sigma(S^{n-1})}\int_{S^{n-1}}\omega_i\omega_j\,d\sigma(\omega)
=\begin{cases} 1/n,&i=j,\\ 0,&i\ne j.\end{cases}
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): take the boundary of the unit ball; divide its surface measure by its total area to form the average.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Expansion

Attach the invariance of unit-sphere surface measure under the coordinate reflections and permutations used in Driver’s symmetry argument in the proof of Proposition 43.14, p. 907.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=127), UC San Diego lecture notes, June 9, 2003, §43.1, proof of Proposition 43.14, printed p. 907, the two coordinate-average displays following (43.25).

## Related topics

- [Effect sizes given selection in Fisher's geometric model](../../../../Biology/quantitative-genetics/linear-mixed-models-and-blup/combining-ability-and-genotype-by-environment-models/pleiotropy-and-stabilizing-selection/stabilizing-selection-on-pleiotropic-traits/effect-sizes-given-selection-in-fisher-s-geometric-model.md): a one-coordinate second moment for an isotropic direction in a genetics model.
