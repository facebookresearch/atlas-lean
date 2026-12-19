# Compact support on both sides of the Fourier transform

Let $n\ge1$ and $f\in L^2(\mathbb R^n;\mathbb C)$. If there are compact sets $A,B\subseteq\mathbb R^n$ such that $f$ vanishes almost everywhere outside $A$ and its Fourier transform $\widehat f$ vanishes almost everywhere outside $B$, then $f=0$ almost everywhere.

## Depends on

- [Angular-frequency Fourier transform in square mean](angular-frequency-fourier-transform-in-square-mean.md)
- [Subspace with prescribed compact spatial and Fourier supports](simultaneous-spatial-and-frequency-support-constraints.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Linearly independent small translates of a compactly supported function](independent-small-translates-of-a-compactly-supported-function.md): the nonzero case gives an infinite independent family in the common support subspace.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): one closed ball contains the spatial supports of the translated functions.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): the compactly supported functions are integrable.
- [$L^2$ Fourier transforms as limits of integrals over balls](../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the integrals stabilize once the ball contains the spatial support.
- [Right translation of the vector Fourier integral](../continuous-character-fourier-integrals/right-translation-of-the-vector-fourier-integral.md): the shift $x\mapsto x-a$ uses the translation vector $-a$ and hence the phase $e^{-ia\cdot\xi}$ in angular frequency.
- [Finite dimensionality under joint compact support](finite-dimensionality-under-joint-compact-support.md): use the common spatial ball and the original frequency set $B$.
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=205), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.1, p. 193, Theorem 7.12 and its proof. See also [Lemma 7.6, p. 190](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=202) for the integral formula on $L^1\cap L^2$. [Lemma 7.2, (7.5), p. 188](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=200) states the translation rule for Schwartz functions and leaves its proof as an exercise.

## Related topics

- [Hardy's uncertainty principle](hardy-uncertainty-principle.md)
