# Linearly independent small translates of a compactly supported function

Let $n\ge 1$ be an integer. Suppose $f$ is a nonzero element of complex $L^2(\mathbb R^n)$ for Lebesgue measure and vanishes almost everywhere outside some compact set. There is a sequence $(a_j)_{j\ge 1}$ in $\mathbb R^n$ tending to zero such that the translates

$$
T_{a_j}f(x)=f(x-a_j),\qquad j\ge 1,
$$

are linearly independent over $\mathbb C$ in $L^2(\mathbb R^n)$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../function-spaces/sobolev-embedding-theorem/e.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md): only the translation $T_a$ is needed.
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Essential supremum of a function](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md): the upper endpoint of the first coordinate for Lebesgue measure restricted to the set where $f$ is nonzero.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md): translation preserves Lebesgue measure, in particular null sets and sets of positive measure.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the supporting compact set is bounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.1, p. 193, last paragraph of the proof of Theorem 7.12 (the spatial support argument for independent translates with translation vectors tending to zero). The restriction on Fourier support in that paragraph is used separately to keep the translates in the same frequency band.
