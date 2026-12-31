# Uniform root comparison for evaluation quotients

Let $X$ be a nonempty projective variety over an algebraically closed valued field $K$ in the section criterion for semiampleness, and $L$ an ample line bundle with a continuous metric bounded in the projective convention. Then the section criterion is equivalent to uniform convergence of the roots of the evaluation quotients to the original metric in the following sense:

$$\lim_{n\to\infty}\sup_{x\in X(K),\ 0\ne v\in L_x}
\frac1n\log\frac{Q_{n,x}(v^{\otimes n})}{\|v\|^n}=0.$$

The limit uses all sufficiently large degrees, not only multiples of a chosen one. The ratio is at least one and independent of the nonzero vector in a fixed fibre.

## Depends on

- [Is Ample Line](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Bounded metrics and quotients of evaluation](bounded-metrics-and-quotients-of-evaluation.md)
- [Semiample metric on an ample line bundle](semiample-metric-on-an-ample-line-bundle.md), for the section criterion.

## Proof depends on

- [Uniform bounds for section generators](uniform-bounds-for-section-generators.md)
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for global generation and finite-dimensionality in high degree.
- [Hilbert’s Nullstellensatz](../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md), for detection of nonzero sections on a reduced variety by $K$-points.

## Expansion

Check the quantifiers in the source. For error $\varepsilon/2$, take a common degree $m$ given by the section criterion. Write $n=qm+r$ with $r$ in a fixed range of $m$ consecutive globally generated degrees. Multiply $q$ copies of the chosen section by a section of degree $r$ with uniformly bounded cost at the same point. This is the block argument of [Fekete’s lemma](../../../Analysis/sequences-and-series/convergence/real-sequences-and-subsequences/fekete-s-subadditive-lemma/the-normalised-limit-of-a-subadditive-sequence.md), allowing missing low degrees. In the reverse direction leave strict slack before choosing a lift from the infimum.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the section criterion and comparison problem.
