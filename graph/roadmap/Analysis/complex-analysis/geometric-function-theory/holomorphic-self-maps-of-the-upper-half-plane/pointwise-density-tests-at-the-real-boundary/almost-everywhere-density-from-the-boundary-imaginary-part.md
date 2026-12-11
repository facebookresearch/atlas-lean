# Almost-everywhere density from the boundary imaginary part

Let $\mu$ represent the Herglotz function $F$, and let $m$ be Lebesgue measure on the line. The limit of $\operatorname{Im}F(x+iy)$ as $y\downarrow0$ exists in $[0,+\infty]$ both $m$-almost everywhere and $\mu$-almost everywhere. For $m$-almost every $x$ it is finite and

$$\frac{d\mu_{\rm ac}}{dm}(x)=\lim_{y\downarrow0}\frac{\operatorname{Im}F(x+iy)}{\pi},$$

where $\mu_{\rm ac}$ is the absolutely continuous part of $\mu$ relative to $m$. The singular part is carried by the set where the imaginary part tends to $+\infty$: it gives zero mass to the complement of that set. This is not an assertion that the set is closed.

## Depends on

- [Symmetric interval densities for a Herglotz measure](symmetric-interval-densities-for-a-herglotz-measure.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue decomposition of a measure](../../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)

## Proof depends on

- [Pointwise density bounds for the boundary imaginary part](pointwise-density-bounds-for-the-boundary-imaginary-part.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): Lebesgue differentiation handles the density of the absolutely continuous component, not the exceptional behavior for the singular measure.

## Expansion

Attach the differentiation-of-measures input of Theorems A.45–A.46, pp. 337–338, including the infinite lower density almost everywhere for the singular part.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=138), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Theorem 3.27, (3.110)–(3.111), p. 126, using Theorem 3.26; §A.10, Theorems A.45–A.46, (A.80), pp. 337–338, for the absolutely continuous density and the carrier of the singular part; see also §3.2, (3.79), p. 116.
- Pinned Mathlib: [VitaliFamily.ae_tendsto_rnDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/Differentiation.lean#L658-L659 "VitaliFamily.ae_tendsto_rnDeriv") identifies the almost-everywhere limit of local mass ratios for a Vitali family. It does not state a boundary value theorem for the Herglotz function.
