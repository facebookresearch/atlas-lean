# Almost-everywhere density from the boundary imaginary part

Let $\mu$ represent the Herglotz function $F$, and let $m$ be Lebesgue measure on the line. The limit of $\operatorname{Im}F(x+iy)$ as $y\downarrow0$ exists in $[0,+\infty]$ both $m$-almost everywhere and $\mu$-almost everywhere. For $m$-almost every $x$ it is finite and

$$\frac{d\mu_{\rm ac}}{dm}(x)=\lim_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi},$$

where $\mu_{\rm ac}$ is the absolutely continuous part of $\mu$ relative to $m$. The singular part is carried by the set where the imaginary part tends to $+\infty$: it gives zero mass to the complement of that set. This is not an assertion that the set is closed.

## Depends on

- [Symmetric interval densities for a Herglotz measure](symmetric-interval-densities-for-a-herglotz-measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)

## Proof depends on

- [Pointwise density bounds for the boundary imaginary part](pointwise-density-bounds-for-the-boundary-imaginary-part.md): wherever the open-interval density converges, squeeze the normalized boundary imaginary part between the same lower and upper density, including when the lower density is infinite.
- [The satellite parameter exceeds one](../../../../../MeasureTheory/differentiation-of-measures/besicovitch-bounded-centers/satellite-parameter-exceeds-one.md): for $E=\mathbb R$ the parameter $\tau_E$ satisfies $\tau_E>1$.
- [Exclusion of large satellite configurations](../../../../../MeasureTheory/differentiation-of-measures/besicovitch-bounded-centers/exclusion-of-large-satellites.md): excluding configurations with $M(\mathbb R)+1$ indices at that parameter gives the Besicovitch covering property on the real line, where $M$ denotes the packing multiplicity.
- [Closed-ball mass ratios and the Radon–Nikodym derivative](closed-ball-mass-ratios.md): for the centered densities in (A.72)–(A.73), use the measure pairs $(\mu,m)$ and $(m,\sigma)$, where $\sigma$ is the singular part of $\mu$. The first ratio is taken $m$-almost everywhere and the second $\sigma$-almost everywhere.
- [Almost-everywhere finiteness of a Radon–Nikodym derivative](finite-radon-nikodym-derivative.md): the weighted mass condition makes $\mu$ finite on every bounded interval, hence $\sigma$-finite, so its density relative to $m$ is finite $m$-almost everywhere.
- [Mutually singular measures have zero Radon–Nikodym derivative](singular-measures-have-zero-derivative.md): the density of $m$ relative to $\sigma$ vanishes $\sigma$-almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Theorem 3.27, (3.110)–(3.111), p. 126, using Theorem 3.26; §A.10, Theorems A.45–A.46, (A.80), pp. 337–338, for the absolutely continuous density and the carrier of the singular part; see also §3.2, (3.79), p. 116.
- Pinned Mathlib: [differentiation by centered closed balls](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Besicovitch.lean#L1077-L1079 "Besicovitch.ae_tendsto_rnDeriv") applies to locally finite measures on the real line. The [zero derivative for mutually singular measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L296 "MeasureTheory.Measure.MutuallySingular.rnDeriv_ae_eq_zero") applies to Lebesgue measure relative to the singular part. Neither result states a Herglotz boundary theorem.
