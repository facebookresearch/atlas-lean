# Interval maps and digit laws

Which interval points have a prescribed sequence of branch choices, and how much probability do they carry? Binary inverse sampling fixes the mass of a whole mesh in finitely many steps. The right-closed Lüroth branches admit every infinite itinerary, whereas a nonintegral dilation admits only some digit strings. In the latter case the orbit of the excluded endpoint determines the invariant density as well as the growth rate of the admissible prefixes.

## Sampling backwards under doubling

The two preimages lie in different halves of the circle. Give the upper half probability $p\in(0,1)$ at each step. The finite-time calculation concerns the masses of half-open intervals, even when the starting law has atoms.

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The biased preimage operator](biased-preimage-operator.md)
- [Doubling undoes one sampling step](doubling-after-one-sample.md)
- [Dyadic masses after finitely many samples](dyadic-masses-after-inverse-sampling.md)
- [Dyadic cells in a weak limit of the samples](dyadic-cells-in-a-weak-limit.md)
- [Uniform approximation on the circle by dyadic steps](uniform-approximation-by-dyadic-steps.md)
- [The law with prescribed dyadic masses](law-with-prescribed-dyadic-masses.md)
- [Weak convergence of biased preimage samples](weak-convergence-of-biased-preimage-samples.md)
- [The unique fixed law of inverse sampling](unique-fixed-law-of-inverse-sampling.md)

Two stronger targets are deferred: [absence of atoms at arbitrary points](properties-of-the-dyadic-law/dyadic-cell-bounds-and-absence-of-atoms.md) and [the sampling error at mesh size $2^{-n}$](properties-of-the-dyadic-law/modulus-bound-for-inverse-sampling.md).

## Following the orbit forwards

The sampling operator $K_p$ has a unique fixed law $\nu_p$. Invariance under the forward map $T(x)=2x\bmod 1$ is a different condition: the point mass $\delta_0$ is also $T$-invariant.

- [Doubling preserves the dyadic law](doubling-preserves-the-dyadic-law.md)
- [A sampled prefix and the starting law](sampled-prefix-and-starting-law.md)
- [Independence of a dyadic prefix and a future event](dyadic-prefix-and-future-event.md)
- [A forward generator for circle multiplication](forward-generator-for-circle-multiplication.md)
- [Density of dyadic steps for the biased law](density-of-dyadic-steps-for-the-biased-law.md)
- [The reduced binary expansion](reduced-binary-expansion.md)
- [Properties of the dyadic law](properties-of-the-dyadic-law/README.md) — fair bias, support, mixing, digit frequencies, singularity and dense orbits.

## Maximizing entropy

For multiplication by an integer $m\ge2$, the entropy comparison is over **all** invariant probabilities. The uniform digit model computes the value for length. To test uniqueness, one needs the distribution of blocks of every length.

- [Uniform digit coding of circle multiplication](uniform-digit-coding-of-circle-multiplication.md)
- [Entropy of doubling for the biased dyadic law](entropy-of-doubling-for-the-biased-dyadic-law.md) — deferred pending the biased coding.
- [Entropy from blocks of circle digits](entropy-from-circle-digit-blocks.md)
- [The unique maximizing law for circle multiplication](maximal-entropy-for-circle-multiplication.md)
- [Topological entropy of circle multiplication](topological-entropy-of-circle-multiplication.md)

## Sources for sampling and entropy

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), École normale supérieure course notes, 20 February 2010 version, E.6.34 A–B, pp. 55–56, 58–60, E.9.40, pp. 93–94, and E.10.56, pp. 103–104.
- Mathlib, [`MeasureTheory.Measure.map_dirac'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Dirac/Basic.lean#L35-L37), for the image of a point mass.

## Other interval maps

- [Inverting Lüroth itineraries and measuring their entropy](luroth-inverse-coding-and-entropy.md)
- [Greedy dilation and the density from the endpoint orbit](endpoint-orbit-and-real-base-dilation.md)
- [Snap-back repellors and two-branch interval maps](snap-back-repellors-and-two-branch-interval-maps/README.md)
- [Approximation in measure by a generating algebra](generating-algebra-approximation.md)
- [Conditional entropy vanishes along refining generators](conditional-entropy-exhaustion.md)
- [A finite time join preserves the partition entropy rate](time-join-preserves-entropy-rate.md)
